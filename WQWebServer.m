//
//  WQWebServer.m
//  WQ Files
//
//  One request per connection (Connection: close), GET, HEAD and PUT, HTTP
//  Basic auth on every request. Routes:
//    /browse/<path>/   folder page        /file/<path>[?dl=1]  open or download
//    /zip/<path>       folder as ZIP      /                    → /browse/
//  <path> is relative to the shared folder; "..", "." and symbolic links are
//  refused, so nothing outside the folder can be reached.
//

#import "WQWebServer.h"
#import "WQWebSupport.h"
#import "WQAccess.h"
#import "WQArchive.h"
#import "WQLaunchServices.h"
#import "WQLocalization.h"
#import "WQTrash.h"
#import "WQUI.h"
#import "WQTheme.h"
#import <UIKit/UIKit.h>
#import <CoreImage/CoreImage.h>
#import <UniformTypeIdentifiers/UniformTypeIdentifiers.h>
#import <Security/Security.h>
#import <arpa/inet.h>
#import <fcntl.h>
#import <ifaddrs.h>
#import <net/if.h>
#import <netinet/in.h>
#import <sys/socket.h>
#import <stdatomic.h>
#import <sys/mount.h>
#import <sys/stat.h>
#import <unistd.h>
#import <math.h>

@implementation WQWebEntry
@end

#pragma mark Sharing password

static NSDictionary *WQSharingPasswordQuery(void)
{
    return @{(__bridge id)kSecClass: (__bridge id)kSecClassGenericPassword,
             (__bridge id)kSecAttrService: @"WQFiles.WiFiSharing",
             (__bridge id)kSecAttrAccount: @"wq"};
}

// Fallback for signers that leave out the keychain entitlement (SecItemAdd
// fails with -34018): the app's own preferences, inside its sandbox.
static NSString *const kWQSharingPasswordPref = @"WQSharingPassword";
static NSString *const kWQSharingReplacePref = @"WQSharingReplaceExisting";

NSString *wq_sharing_password(void)
{
    NSString *stored = [NSUserDefaults.standardUserDefaults stringForKey:kWQSharingPasswordPref];
    if (stored.length) return stored;
    NSMutableDictionary *query = [WQSharingPasswordQuery() mutableCopy];
    query[(__bridge id)kSecReturnData] = @YES;
    query[(__bridge id)kSecMatchLimit] = (__bridge id)kSecMatchLimitOne;
    CFTypeRef result = NULL;
    if (SecItemCopyMatching((__bridge CFDictionaryRef)query, &result) != errSecSuccess || !result) return nil;
    NSData *data = (__bridge_transfer NSData *)result;
    NSString *password = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding];
    return password.length ? password : nil;
}

BOOL wq_set_sharing_password(NSString *password)
{
    SecItemDelete((__bridge CFDictionaryRef)WQSharingPasswordQuery());
    [NSUserDefaults.standardUserDefaults removeObjectForKey:kWQSharingPasswordPref];
    if (!password.length) return YES;
    NSMutableDictionary *item = [WQSharingPasswordQuery() mutableCopy];
    item[(__bridge id)kSecValueData] = [password dataUsingEncoding:NSUTF8StringEncoding];
    item[(__bridge id)kSecAttrAccessible] = (__bridge id)kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly;
    OSStatus status = SecItemAdd((__bridge CFDictionaryRef)item, NULL);
    if (status == errSecSuccess) return YES;
    wq_log(@"wifi sharing: keychain refused the password (%d); kept in the app's preferences instead", (int)status);
    [NSUserDefaults.standardUserDefaults setObject:password forKey:kWQSharingPasswordPref];
    return YES;
}

void wq_edit_sharing_password(UIViewController *host, void (^done)(void))
{
    NSString *current = wq_sharing_password();
    UIAlertController *alert = wq_alert_controller(@"Sharing Password",
        @"A fixed password for Wi-Fi Sharing. The user is always “wq”.", UIAlertControllerStyleAlert);
    [alert addTextFieldWithConfigurationHandler:^(UITextField *field) {
        field.text = current;
        field.placeholder = WQLocalized(@"At least 6 characters.");
        field.autocapitalizationType = UITextAutocapitalizationTypeNone;
        field.autocorrectionType = UITextAutocorrectionTypeNo;
        field.spellCheckingType = UITextSpellCheckingTypeNo;
        field.clearButtonMode = UITextFieldViewModeAlways;
    }];
    [alert addAction:wq_alert_action(@"Cancel", UIAlertActionStyleCancel, nil)];
    if (current) {
        [alert addAction:wq_alert_action(@"Use Random Password", UIAlertActionStyleDestructive, ^(UIAlertAction *__unused a) {
            wq_set_sharing_password(nil);
            if (done) done();
        })];
    }
    __weak UIViewController *weakHost = host;
    [alert addAction:wq_alert_action(@"Save", UIAlertActionStyleDefault, ^(UIAlertAction *__unused a) {
        NSString *text = alert.textFields.firstObject.text ?: @"";
        if (text.length < 6) {
            wq_alert(weakHost, @"Sharing Password", @"At least 6 characters.");
            return;
        }
        if (!wq_set_sharing_password(text)) {
            wq_alert(weakHost, @"Sharing Password", @"The password could not be saved in the keychain.");
            return;
        }
        if (done) done();
    })];
    [host presentViewController:alert animated:YES completion:nil];
}

static const NSUInteger kWQWebMaxHeader = 16384;
static const NSUInteger kWQWebMaxConnections = 12;
static const CFTimeInterval kWQWebHeaderSeconds = 20;
// One address gets at most this many of the connections, so a single device
// on the network cannot take them all (a browser uses up to six).
static const NSUInteger kWQWebMaxPerAddress = 8;
// How long a request waits for the one ZIP that may be built at a time.
static const CFTimeInterval kWQWebZipWaitSeconds = 120;

// Whether the other end has closed the connection. Looks without taking
// anything: a request has been read in full when this is asked.
static BOOL WQWebClientGone(int fd)
{
    char byte;
    ssize_t n = recv(fd, &byte, 1, MSG_PEEK | MSG_DONTWAIT);
    return n == 0 || (n < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR);
}

// The address a connection comes from, as text; "?" when it can't be read.
static NSString *WQWebPeerAddress(const struct sockaddr_storage *peer)
{
    char text[INET6_ADDRSTRLEN] = "";
    if (peer->ss_family == AF_INET)
        inet_ntop(AF_INET, &((const struct sockaddr_in *)peer)->sin_addr, text, sizeof text);
    else if (peer->ss_family == AF_INET6)
        inet_ntop(AF_INET6, &((const struct sockaddr_in6 *)peer)->sin6_addr, text, sizeof text);
    return text[0] ? @(text) : @"?";
}
static const size_t kWQWebChunk = 256 * 1024;

static NSString *WQWebEncode(NSString *component)
{
    static NSCharacterSet *allowed;
    static dispatch_once_t once;
    dispatch_once(&once, ^{
        NSMutableCharacterSet *set = [NSMutableCharacterSet alphanumericCharacterSet];
        [set addCharactersInString:@"-._~"];
        allowed = [set copy];
    });
    return [component stringByAddingPercentEncodingWithAllowedCharacters:allowed] ?: @"";
}

static NSString *WQWebEncodePath(NSArray<NSString *> *components)
{
    NSMutableArray *parts = [NSMutableArray new];
    for (NSString *c in components) [parts addObject:WQWebEncode(c)];
    return [parts componentsJoinedByString:@"/"];
}

static BOOL WQWebLooksLikeUUID(NSString *name)
{
    return name.length == 36 && [[NSUUID alloc] initWithUUIDString:name] != nil;
}

static NSString *WQWebCSSColor(UIColor *color)
{
    CGFloat r = 0, g = 0, b = 0, a = 0;
    [color getRed:&r green:&g blue:&b alpha:&a];
    return [NSString stringWithFormat:@"rgba(%d,%d,%d,%.2f)", (int)lround(MIN(1, MAX(0, r)) * 255),
            (int)lround(MIN(1, MAX(0, g)) * 255), (int)lround(MIN(1, MAX(0, b)) * 255), a];
}

static BOOL WQWebSend(int fd, const void *bytes, size_t length)
{
    const char *p = bytes;
    while (length > 0) {
        ssize_t n = send(fd, p, length, 0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return NO;
        p += n;
        length -= (size_t)n;
    }
    return YES;
}

@interface WQWebItem : NSObject
@property (nonatomic, copy) NSString *name, *path;
@property (nonatomic, copy, nullable) NSString *label;
@property (nonatomic) BOOL isDir, isLink, readable;
@property (nonatomic) unsigned long long size;
@property (nonatomic, strong, nullable) NSDate *modified;
@end
@implementation WQWebItem
@end

@interface WQWebServer ()
- (void)handleMCP:(int)fd headers:(NSDictionary<NSString *, NSString *> *)headers early:(NSData *)early;
- (NSArray<NSDictionary *> *)mcpTools;
- (NSDictionary *)mcpToolCall:(NSString *)name arguments:(NSDictionary *)arguments;
- (NSArray<NSDictionary *> *)mcpResources;
- (NSDictionary *)mcpReadResource:(NSString *)uri;
- (NSArray<NSDictionary *> *)mcpPrompts;
- (NSDictionary *)mcpGetPrompt:(NSString *)name arguments:(NSDictionary *)arguments;
- (NSDictionary *)mcpComplete:(NSDictionary *)params;
- (void)respondMCP:(int)fd status:(int)status object:(NSDictionary *)object version:(nullable NSString *)version;
- (int)mcpOpenRegularPath:(NSString *)path expected:(const struct stat *)expected;
@end

// Bytes promised to uploads in progress, across all servers.
static unsigned long long gWQWebReserved;
static NSLock *WQWebSpaceLock(void)
{
    static NSLock *lock;
    static dispatch_once_t once;
    dispatch_once(&once, ^{ lock = [NSLock new]; });
    return lock;
}

static BOOL WQWebReserveSpace(unsigned long long length, unsigned long long reservation, unsigned long long available)
{
    NSLock *lock = WQWebSpaceLock();
    [lock lock];
    unsigned long long unreserved = available > gWQWebReserved ? available - gWQWebReserved : 0;
    BOOL fits = WQWebUploadFits(length, unreserved) && gWQWebReserved <= ULLONG_MAX - reservation;
    if (fits) gWQWebReserved += reservation;
    [lock unlock];
    return fits;
}

@interface WQWebReservation : NSObject
- (instancetype)initWithBytes:(unsigned long long)bytes;
@end

@implementation WQWebReservation {
    unsigned long long _bytes;
}
- (instancetype)initWithBytes:(unsigned long long)bytes
{
    if ((self = [super init])) _bytes = bytes;
    return self;
}
- (void)dealloc
{
    if (!_bytes) return;
    NSLock *lock = WQWebSpaceLock();
    [lock lock];
    gWQWebReserved -= MIN(_bytes, gWQWebReserved);
    [lock unlock];
}
@end

@implementation WQWebServer {
    NSString *_root, *_title;
    NSDictionary<NSString *, WQWebEntry *> *_entries;
    int _listenFD;
    dispatch_source_t _source;
    dispatch_semaphore_t _slots;
    NSData *_expectedAuth;
    // Wrong passwords in a row, per remote address and for all together;
    // all under @synchronized(self). See WQWebAuthLockout.
    NSMutableDictionary<NSString *, NSNumber *> *_peerFailures, *_peerBlockedUntil;
    NSUInteger _authFailures;
    CFAbsoluteTime _authBlockedUntil;
    atomic_bool _stopped;
    atomic_uint _uploadsInFlight;
    NSLock *_publishLock;
    NSMutableSet<NSNumber *> *_clients;      // accepted sockets still being served; guarded by _publishLock
    NSCountedSet<NSString *> *_addresses;    // connections per remote address; guarded by _publishLock
    NSArray<NSString *> *_sharedRoots;       // real paths everything served must lie in
}

// The real path of a shared folder (as F_GETPATH reports it), for checking
// that what was opened lies inside it.
static NSString *WQWebRealPath(NSString *path)
{
    char buffer[PATH_MAX];
    if (realpath(path.fileSystemRepresentation, buffer)) path = @(buffer);
    if ([path hasPrefix:@"/var/"]) return [@"/private" stringByAppendingString:path];
    return path;
}

- (instancetype)initWithRoot:(NSString *)root title:(NSString *)title rootEntries:(NSArray<WQWebEntry *> *)entries
{
    if ((self = [super init])) {
        _root = [root copy];
        _title = [title copy];
        if (entries.count) {
            NSMutableDictionary *byName = [NSMutableDictionary new];
            for (WQWebEntry *e in entries) if (e.path.lastPathComponent.length) byName[e.path.lastPathComponent] = e;
            _entries = byName;
        }
        _listenFD = -1;
        atomic_init(&_stopped, false);
        _publishLock = [NSLock new];
        _clients = [NSMutableSet new];
        NSMutableArray *roots = [NSMutableArray arrayWithObject:WQWebRealPath(_root)];
        for (WQWebEntry *e in _entries.allValues) [roots addObject:WQWebRealPath(e.path)];
        _sharedRoots = roots;
        _user = @"wq";
        _password = wq_sharing_password() ?: [WQWebServer randomPassword];
        _slots = dispatch_semaphore_create(kWQWebMaxConnections);
        NSString *pair = [NSString stringWithFormat:@"%@:%@", _user, _password];
        _expectedAuth = [pair dataUsingEncoding:NSUTF8StringEncoding];
    }
    return self;
}

- (void)dealloc
{
    [self stop];
}

- (NSUInteger)activeUploads
{
    return atomic_load(&_uploadsInFlight);
}

+ (NSString *)randomPassword
{
    // No 0/O, 1/l/I: it is read off the screen and typed.
    static const char alphabet[] = "abcdefghjkmnpqrstuvwxyz23456789";
    uint8_t bytes[8];
    if (SecRandomCopyBytes(kSecRandomDefault, sizeof bytes, bytes) != errSecSuccess) arc4random_buf(bytes, sizeof bytes);
    char out[sizeof bytes + 1];
    for (size_t i = 0; i < sizeof bytes; i++) out[i] = alphabet[bytes[i] % (sizeof alphabet - 1)];
    out[sizeof bytes] = 0;
    return @(out);
}

// The Wi-Fi IPv4 address (en0), another network port (en*), or a Personal
// Hotspot one (bridge*).
+ (nullable NSString *)wifiAddress
{
    struct ifaddrs *list = NULL;
    if (getifaddrs(&list) != 0) return nil;
    NSString *wifi = nil, *wired = nil, *hotspot = nil;
    for (struct ifaddrs *i = list; i; i = i->ifa_next) {
        if (!i->ifa_addr || i->ifa_addr->sa_family != AF_INET) continue;
        if (!(i->ifa_flags & IFF_UP) || !(i->ifa_flags & IFF_RUNNING) || (i->ifa_flags & IFF_LOOPBACK)) continue;
        char text[INET_ADDRSTRLEN] = {0};
        inet_ntop(AF_INET, &((struct sockaddr_in *)i->ifa_addr)->sin_addr, text, sizeof text);
        NSString *name = @(i->ifa_name), *address = @(text);
        if ([address hasPrefix:@"169.254."]) continue;   // link-local, no DHCP
        if ([name isEqualToString:@"en0"]) wifi = address;
        else if ([name hasPrefix:@"en"] && !wired) wired = address;   // e.g. an iPad's USB Ethernet
        else if ([name hasPrefix:@"bridge"] && !hotspot) hotspot = address;
    }
    freeifaddrs(list);
    return wifi ?: wired ?: hotspot;
}

- (BOOL)start:(NSString **)errorText
{
    if (_running) return YES;
    NSString *ip = [WQWebServer wifiAddress];
    if (!ip) {
        if (errorText) *errorText = WQLocalized(@"Not connected to Wi-Fi. Connect to a Wi-Fi network (or turn on Personal Hotspot) and try again.");
        return NO;
    }
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) {
        if (errorText) *errorText = @(strerror(errno));
        return NO;
    }
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
    struct sockaddr_in addr = {0};
    addr.sin_len = sizeof addr;
    addr.sin_family = AF_INET;
    inet_pton(AF_INET, ip.UTF8String, &addr.sin_addr);
    BOOL bound = NO;
    for (int port = 8080; port <= 8099 && !bound; port++) {
        addr.sin_port = htons((uint16_t)port);
        bound = bind(fd, (struct sockaddr *)&addr, sizeof addr) == 0;
    }
    if (!bound) {
        addr.sin_port = 0;
        bound = bind(fd, (struct sockaddr *)&addr, sizeof addr) == 0;
    }
    socklen_t len = sizeof addr;
    if (!bound || listen(fd, 16) != 0 || getsockname(fd, (struct sockaddr *)&addr, &len) != 0) {
        if (errorText) *errorText = @(strerror(errno));
        close(fd);
        return NO;
    }
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
    _listenFD = fd;
    _stopped = NO;
    _address = [NSString stringWithFormat:@"http://%@:%d/", ip, ntohs(addr.sin_port)];
    dispatch_queue_t queue = dispatch_queue_create("wq.web.accept", DISPATCH_QUEUE_SERIAL);
    _source = dispatch_source_create(DISPATCH_SOURCE_TYPE_READ, (uintptr_t)fd, 0, queue);
    __weak typeof(self) weakSelf = self;
    dispatch_source_set_event_handler(_source, ^{ [weakSelf acceptConnections]; });
    dispatch_source_set_cancel_handler(_source, ^{ close(fd); });
    dispatch_resume(_source);
    _running = YES;
    wq_log(@"wifi sharing: serving %@ at %@", _root, _address);
    return YES;
}

- (void)stop
{
    if (!_running) return;
    _running = NO;
    [_publishLock lock];
    _stopped = YES;
    // Requests already accepted end now too: their sockets are shut down, so
    // a listing or download in progress fails instead of finishing after Stop.
    for (NSNumber *client in _clients) shutdown(client.intValue, SHUT_RDWR);
    [_publishLock unlock];
    if (_source) dispatch_source_cancel(_source);
    _source = nil;
    _listenFD = -1;
    wq_log(@"wifi sharing: stopped");
}

- (void)acceptConnections
{
    for (;;) {
        struct sockaddr_storage peer = {0};
        socklen_t peerLength = sizeof peer;
        int client = accept(_listenFD, (struct sockaddr *)&peer, &peerLength);
        if (client < 0) return;
        NSString *address = WQWebPeerAddress(&peer);
        int one = 1, flags = fcntl(client, F_GETFL);
        if (flags >= 0) fcntl(client, F_SETFL, flags & ~O_NONBLOCK);
        setsockopt(client, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
        struct timeval timeout = {.tv_sec = 30};
        setsockopt(client, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof timeout);
        setsockopt(client, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof timeout);
        if (dispatch_semaphore_wait(_slots, DISPATCH_TIME_NOW) != 0) {   // too many at once
            static const char busy[] = "HTTP/1.1 503 Service Unavailable\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";
            WQWebSend(client, busy, sizeof busy - 1);
            close(client);
            continue;
        }
        [_publishLock lock];
        BOOL stopped = _stopped;
        if (!_addresses) _addresses = [NSCountedSet new];
        BOOL crowded = !stopped && [_addresses countForObject:address] >= kWQWebMaxPerAddress;
        if (!stopped && !crowded) {
            [_clients addObject:@(client)];
            [_addresses addObject:address];
        }
        [_publishLock unlock];
        if (stopped || crowded) {
            if (crowded) {
                static const char busy[] = "HTTP/1.1 503 Service Unavailable\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";
                WQWebSend(client, busy, sizeof busy - 1);
            }
            close(client);
            dispatch_semaphore_signal(_slots);
            continue;
        }
        dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
            @autoreleasepool { [self handleConnection:client from:address]; }
            // Out of the set before close: Stop never shuts down a reused number.
            [self->_publishLock lock];
            [self->_clients removeObject:@(client)];
            [self->_addresses removeObject:address];
            [self->_publishLock unlock];
            close(client);
            dispatch_semaphore_signal(self->_slots);
        });
    }
}

#pragma mark Requests

- (void)handleConnection:(int)fd from:(NSString *)peer
{
    NSMutableData *buffer = [NSMutableData new];
    char chunk[4096];
    NSRange end = {NSNotFound, 0};
    // The whole header within this time: the 30 s receive timeout alone lets
    // a client that sends a byte now and then keep one of the few
    // connection slots for good.
    CFAbsoluteTime headerDeadline = CFAbsoluteTimeGetCurrent() + kWQWebHeaderSeconds;
    while (end.location == NSNotFound) {
        if (CFAbsoluteTimeGetCurrent() > headerDeadline) return;
        ssize_t n = recv(fd, chunk, sizeof chunk, 0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return;
        [buffer appendBytes:chunk length:(NSUInteger)n];
        if (buffer.length > kWQWebMaxHeader) {
            [self respond:fd status:431 type:@"text/plain" body:[@"Request too large" dataUsingEncoding:NSUTF8StringEncoding] head:NO extra:nil];
            return;
        }
        end = [buffer rangeOfData:[NSData dataWithBytes:"\r\n\r\n" length:4] options:0 range:NSMakeRange(0, buffer.length)];
    }
    NSString *head = [[NSString alloc] initWithData:[buffer subdataWithRange:NSMakeRange(0, end.location)] encoding:NSISOLatin1StringEncoding];
    NSArray<NSString *> *lines = [head componentsSeparatedByString:@"\r\n"];
    NSArray<NSString *> *requestLine = [lines.firstObject componentsSeparatedByString:@" "];
    if (requestLine.count != 3) return;
    NSString *method = requestLine[0], *target = requestLine[1];
    NSMutableDictionary<NSString *, NSString *> *headers = [NSMutableDictionary new];
    for (NSUInteger i = 1; i < lines.count; i++) {
        NSRange colon = [lines[i] rangeOfString:@":"];
        if (colon.location == NSNotFound) continue;
        headers[[lines[i] substringToIndex:colon.location].lowercaseString] =
            [[lines[i] substringFromIndex:colon.location + 1] stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceCharacterSet];
    }
    BOOL isHead = [method isEqualToString:@"HEAD"];
    NSTimeInterval blockedFor = 0;
    BOOL attempt = headers[@"authorization"] != nil;
    @synchronized (self) {
        CFAbsoluteTime now = CFAbsoluteTimeGetCurrent();
        blockedFor = MAX(_authBlockedUntil, _peerBlockedUntil[peer].doubleValue) - now;
    }
    if (attempt && blockedFor > 0) {
        // Not even looked at: a guess made now must not learn whether it was right.
        [self respond:fd status:429 type:@"text/plain; charset=utf-8"
                 body:[WQLocalized(@"WQ Files: password required.") dataUsingEncoding:NSUTF8StringEncoding]
                 head:isHead extra:@{@"Retry-After": [NSString stringWithFormat:@"%.0f", ceil(blockedFor)]}];
        return;
    }
    BOOL authorized = [self authorized:headers[@"authorization"]];
    if (attempt) {
        @synchronized (self) {
            if (!_peerFailures) { _peerFailures = [NSMutableDictionary new]; _peerBlockedUntil = [NSMutableDictionary new]; }
            if (authorized) {
                _authFailures = 0;
                [_peerFailures removeObjectForKey:peer];
                [_peerBlockedUntil removeObjectForKey:peer];
            } else {
                // The guessing address is the one that waits: one device on
                // the network can no longer lock everyone else out. All
                // addresses together still have a limit, far higher, for a
                // device that keeps changing its address.
                if (_peerFailures.count >= 256 && !_peerFailures[peer]) { [_peerFailures removeAllObjects]; [_peerBlockedUntil removeAllObjects]; }
                NSUInteger failures = _peerFailures[peer].unsignedIntegerValue + 1;
                _peerFailures[peer] = @(failures);
                NSTimeInterval lockout = WQWebAuthLockout(failures);
                if (lockout > 0) {
                    _peerBlockedUntil[peer] = @(CFAbsoluteTimeGetCurrent() + lockout);
                    wq_log(@"wifi sharing: %lu wrong passwords in a row from %@; refusing its sign-ins for %.0f s",
                           (unsigned long)failures, peer, lockout);
                }
                NSTimeInterval everyone = WQWebAuthLockoutForAll(++_authFailures);
                if (everyone > 0) {
                    _authBlockedUntil = CFAbsoluteTimeGetCurrent() + everyone;
                    wq_log(@"wifi sharing: %lu wrong passwords in a row from all addresses; refusing sign-ins for %.0f s",
                           (unsigned long)_authFailures, everyone);
                }
            }
        }
    }
    if (!authorized) {
        if (attempt) usleep(800000);   // slows down guessing
        [self respond:fd status:401 type:@"text/plain; charset=utf-8"
                 body:[WQLocalized(@"WQ Files: password required.") dataUsingEncoding:NSUTF8StringEncoding]
                 head:isHead extra:@{@"WWW-Authenticate": @"Basic realm=\"WQ Files\", charset=\"UTF-8\""}];
        return;
    }
    if ([target isEqualToString:@"/mcp"]) {
        if ([method isEqualToString:@"POST"]) {
            NSUInteger bodyStart = end.location + 4;
            [self handleMCP:fd headers:headers early:[buffer subdataWithRange:NSMakeRange(bodyStart, buffer.length - bodyStart)]];
        } else {
            [self respond:fd status:405 type:@"application/json" body:[NSData data] head:NO extra:@{@"Allow": @"POST"}];
        }
        return;
    }
    if ([method isEqualToString:@"PUT"]) {
        NSUInteger bodyStart = end.location + 4;
        [self handleUpload:fd target:target headers:headers
                     early:[buffer subdataWithRange:NSMakeRange(bodyStart, buffer.length - bodyStart)]];
        return;
    }
    if ([method isEqualToString:@"GET"] && [target hasPrefix:@"/upload/"]) {
        [self answerUploadCheck:fd target:target headers:headers];
        return;
    }
    if (!isHead && ![method isEqualToString:@"GET"]) {
        [self respond:fd status:405 type:@"text/plain" body:[@"Not allowed" dataUsingEncoding:NSUTF8StringEncoding]
                 head:NO extra:@{@"Allow": @"GET, HEAD, PUT"}];
        return;
    }
    NSString *query = @"";
    NSRange q = [target rangeOfString:@"?"];
    if (q.location != NSNotFound) {
        query = [target substringFromIndex:q.location + 1];
        target = [target substringToIndex:q.location];
    }
    NSString *line = [NSString stringWithFormat:@"%@ %@", method, target.stringByRemovingPercentEncoding ?: target];
    void (^log)(NSString *) = self.requestHandler;
    if (log) dispatch_async(dispatch_get_main_queue(), ^{ log(line); });

    if ([target isEqualToString:@"/app.js"]) {
        [self respond:fd status:200 type:@"text/javascript; charset=utf-8" body:[kWQWebScript dataUsingEncoding:NSUTF8StringEncoding]
                 head:isHead extra:nil];
        return;
    }
    if ([target isEqualToString:@"/"] || [target isEqualToString:@"/browse"]) {
        [self respond:fd status:302 type:@"text/plain" body:[NSData data] head:isHead extra:@{@"Location": @"/browse/"}];
        return;
    }
    NSString *route = nil;
    for (NSString *r in @[@"/browse/", @"/file/", @"/zip/"]) if ([target hasPrefix:r]) { route = r; break; }
    NSArray<NSString *> *components = route ? WQWebPathComponents([target substringFromIndex:route.length]) : nil;
    if (!components) {
        [self respondError:fd status:404 message:WQLocalized(@"Not found.") head:isHead];
        return;
    }
    struct stat st;
    NSString *path = [self resolve:components stat:&st];
    if (!path) {
        [self respondError:fd status:404 message:WQLocalized(@"Not found.") head:isHead];
        return;
    }
    if ([route isEqualToString:@"/browse/"]) {
        if (!S_ISDIR(st.st_mode)) {
            [self respond:fd status:302 type:@"text/plain" body:[NSData data] head:isHead
                    extra:@{@"Location": [@"/file/" stringByAppendingString:WQWebEncodePath(components)]}];
            return;
        }
        [self respond:fd status:200 type:@"text/html; charset=utf-8"
                 body:[[self pageFor:path components:components] dataUsingEncoding:NSUTF8StringEncoding] head:isHead
                extra:@{@"Content-Security-Policy": @"default-src 'none'; style-src 'unsafe-inline'; img-src data:; script-src 'self'; connect-src 'self'"}];
    } else if ([route isEqualToString:@"/file/"]) {
        if (!S_ISREG(st.st_mode)) {
            [self respondError:fd status:404 message:WQLocalized(@"Not found.") head:isHead];
            return;
        }
        BOOL download = [[query componentsSeparatedByString:@"&"] containsObject:@"dl=1"];
        [self sendFile:fd path:path expected:&st download:download range:headers[@"range"] head:isHead];
    } else {
        if (!S_ISDIR(st.st_mode)) {
            [self respondError:fd status:404 message:WQLocalized(@"Not found.") head:isHead];
            return;
        }
        [self sendZip:fd path:path components:components head:isHead];
    }
}

#pragma mark MCP

static const NSUInteger kWQWebMCPMaxBody = 4 * 1024 * 1024;
static const NSUInteger kWQWebMCPMaxRead = 512 * 1024;
static const NSUInteger kWQWebMCPMaxWrite = 2 * 1024 * 1024;

static BOOL WQWebMCPVersionSupported(NSString *version)
{
    return version.length && [@[@"2025-11-25", @"2025-06-18", @"2025-03-26"] containsObject:version];
}

static BOOL WQWebMCPAcceptsType(NSString *header, NSString *wanted)
{
    for (NSString *part in [header componentsSeparatedByString:@","]) {
        NSString *type = [[part componentsSeparatedByString:@";"].firstObject
                          stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceAndNewlineCharacterSet];
        if ([type caseInsensitiveCompare:wanted] == NSOrderedSame) return YES;
    }
    return NO;
}

static NSDictionary *WQWebMCPRPCError(id requestID, NSInteger code, NSString *message)
{
    return @{@"jsonrpc": @"2.0", @"id": requestID ?: NSNull.null,
             @"error": @{@"code": @(code), @"message": message ?: @"Protocol error"}};
}

- (int)mcpOpenRegularPath:(NSString *)path expected:(const struct stat *)expected
{
    int fd = wq_open_for_reading(path);
    struct stat opened;
    if (fd < 0 || fstat(fd, &opened) != 0 || !S_ISREG(opened.st_mode) ||
        (expected && (opened.st_dev != expected->st_dev || opened.st_ino != expected->st_ino)) ||
        ![self isInsideShared:fd]) {
        if (fd >= 0) close(fd);
        return -1;
    }
    return fd;
}

- (void)respondMCP:(int)fd status:(int)status object:(NSDictionary *)object version:(NSString *)version
{
    NSData *body = [NSJSONSerialization dataWithJSONObject:object options:NSJSONWritingFragmentsAllowed error:nil] ?: [NSData data];
    NSMutableDictionary *headers = [NSMutableDictionary dictionary];
    if (version.length) headers[@"MCP-Protocol-Version"] = version;
    [self respond:fd status:status type:@"application/json" body:body head:NO extra:headers];
}

- (void)handleMCP:(int)fd headers:(NSDictionary<NSString *,NSString *> *)headers early:(NSData *)early
{
    void (^log)(NSString *) = self.requestHandler;
    if (log) dispatch_async(dispatch_get_main_queue(), ^{ log(@"POST /mcp"); });

    NSString *accept = headers[@"accept"] ?: @"";
    if (!WQWebMCPAcceptsType(accept, @"application/json") ||
        !WQWebMCPAcceptsType(accept, @"text/event-stream")) {
        [self respond:fd status:406 type:@"text/plain; charset=utf-8"
                 body:[@"MCP Accept must include application/json and text/event-stream" dataUsingEncoding:NSUTF8StringEncoding]
                 head:NO extra:nil];
        return;
    }
    NSString *contentType = headers[@"content-type"].lowercaseString ?: @"";
    if (![contentType isEqualToString:@"application/json"] && ![contentType hasPrefix:@"application/json;"]) {
        [self respond:fd status:400 type:@"text/plain; charset=utf-8" body:[@"MCP requires application/json" dataUsingEncoding:NSUTF8StringEncoding]
                 head:NO extra:nil];
        return;
    }
    if (headers[@"transfer-encoding"]) {
        [self respond:fd status:400 type:@"text/plain; charset=utf-8" body:[@"Transfer-Encoding is not supported" dataUsingEncoding:NSUTF8StringEncoding]
                 head:NO extra:nil];
        return;
    }
    unsigned long long contentLength = 0;
    if (!WQWebParseUnsigned(headers[@"content-length"], &contentLength) || contentLength > kWQWebMCPMaxBody) {
        [self respond:fd status:400 type:@"text/plain; charset=utf-8" body:[@"Invalid or oversized Content-Length" dataUsingEncoding:NSUTF8StringEncoding]
                 head:NO extra:nil];
        return;
    }
    NSMutableData *body = [NSMutableData dataWithData:[early subdataWithRange:NSMakeRange(0, MIN((NSUInteger)contentLength, early.length))]];
    char chunk[16384];
    while (body.length < contentLength) {
        size_t wanted = MIN(sizeof chunk, (size_t)(contentLength - body.length));
        ssize_t n = recv(fd, chunk, wanted, 0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return;
        [body appendBytes:chunk length:(NSUInteger)n];
    }
    id message = [NSJSONSerialization JSONObjectWithData:body options:NSJSONReadingFragmentsAllowed error:nil];
    if (![message isKindOfClass:NSDictionary.class]) {
        [self respondMCP:fd status:400 object:WQWebMCPRPCError(NSNull.null, -32700, @"Parse error") version:nil];
        return;
    }
    NSDictionary *request = message;
    id requestID = request[@"id"];
    BOOL hasID = request[@"id"] != nil;
    NSString *method = [request[@"method"] isKindOfClass:NSString.class] ? request[@"method"] : nil;
    NSDictionary *params = [request[@"params"] isKindOfClass:NSDictionary.class] ? request[@"params"] : @{};
    BOOL invalidID = hasID && (![requestID isKindOfClass:NSString.class] &&
        (![requestID isKindOfClass:NSNumber.class] || CFGetTypeID((__bridge CFTypeRef)requestID) == CFBooleanGetTypeID() ||
         floor([requestID doubleValue]) != [requestID doubleValue]));
    if (![request[@"jsonrpc"] isEqual:@"2.0"] || !method ||
        (request[@"params"] && ![request[@"params"] isKindOfClass:NSDictionary.class]) ||
        invalidID) {
        [self respondMCP:fd status:400 object:WQWebMCPRPCError(hasID ? requestID : NSNull.null, -32600, @"Invalid Request") version:nil];
        return;
    }
    NSString *version = headers[@"mcp-protocol-version"];
    if (![method isEqualToString:@"initialize"] && !WQWebMCPVersionSupported(version)) {
        if (hasID) [self respondMCP:fd status:400 object:WQWebMCPRPCError(requestID, -32600, @"A supported MCP-Protocol-Version header is required") version:nil];
        else [self respond:fd status:400 type:@"application/json" body:[NSData data] head:NO extra:nil];
        return;
    }
    if ([method hasPrefix:@"notifications/"]) {
        if (hasID) [self respondMCP:fd status:400 object:WQWebMCPRPCError(requestID, -32600, @"Notifications must not include an id") version:nil];
        else [self respond:fd status:202 type:@"application/json" body:[NSData data] head:NO extra:nil];
        return;
    }
    if (!hasID) {
        [self respondMCP:fd status:400 object:WQWebMCPRPCError(NSNull.null, -32600, @"Requests must include an id") version:version];
        return;
    }

    NSDictionary *result = nil;
    if ([method isEqualToString:@"initialize"]) {
        NSString *requested = [params[@"protocolVersion"] isKindOfClass:NSString.class] ? params[@"protocolVersion"] : nil;
        NSDictionary *clientInfo = [params[@"clientInfo"] isKindOfClass:NSDictionary.class] ? params[@"clientInfo"] : nil;
        NSDictionary *clientCapabilities = [params[@"capabilities"] isKindOfClass:NSDictionary.class] ? params[@"capabilities"] : nil;
        if (!requested.length || !clientInfo[@"name"] || ![clientInfo[@"name"] isKindOfClass:NSString.class] ||
            ![clientInfo[@"name"] length] || !clientInfo[@"version"] ||
            ![clientInfo[@"version"] isKindOfClass:NSString.class] || ![clientInfo[@"version"] length] || !clientCapabilities) {
            [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32602, @"initialize requires protocolVersion, clientInfo name/version, and capabilities") version:nil];
            return;
        }
        version = WQWebMCPVersionSupported(requested) ? requested : @"2025-11-25";
        result = @{@"protocolVersion": version,
                   @"capabilities": @{@"tools": @{}, @"resources": @{}, @"prompts": @{}, @"completions": @{}},
                   @"serverInfo": @{@"name": @"WQ Files", @"version": NSBundle.mainBundle.infoDictionary[@"CFBundleShortVersionString"] ?: @"0"},
                   @"instructions": @"File tools and resources are restricted to the folder shared in WQ Files. File changes are disabled until Allow MCP Changes is enabled in the sharing screen."};
    } else if ([method isEqualToString:@"ping"]) {
        result = @{};
    } else if ([method isEqualToString:@"tools/list"]) {
        result = @{@"tools": [self mcpTools]};
    } else if ([method isEqualToString:@"resources/list"]) {
        NSArray *resources = [self mcpResources];
        unsigned long long offset = 0;
        NSString *cursor = [params[@"cursor"] isKindOfClass:NSString.class] ? params[@"cursor"] : nil;
        if (params[@"cursor"] && (!cursor.length || !WQWebParseUnsigned(cursor, &offset) || offset > resources.count)) {
            [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32602, @"Invalid resources/list cursor") version:version];
            return;
        }
        NSUInteger start = (NSUInteger)offset;
        NSUInteger end = MIN(resources.count, start + 100);
        NSMutableDictionary *page = [@{@"resources": [resources subarrayWithRange:NSMakeRange(start, end - start)]} mutableCopy];
        if (end < resources.count) page[@"nextCursor"] = [NSString stringWithFormat:@"%lu", (unsigned long)end];
        result = page;
    } else if ([method isEqualToString:@"resources/templates/list"]) {
        result = @{@"resourceTemplates": @[@{
            @"uriTemplate": @"wqfile://shared/{path}", @"name": @"Shared file",
            @"description": @"Read a regular file beneath the selected shared folder. Large files are limited to 512 KiB per resource read; use the read_file tool with offset and length for chunked access.",
            @"mimeType": @"application/octet-stream"}]};
    } else if ([method isEqualToString:@"resources/read"]) {
        NSString *uri = [params[@"uri"] isKindOfClass:NSString.class] ? params[@"uri"] : nil;
        if (!uri) {
            [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32602, @"resources/read requires a uri") version:version];
            return;
        }
        result = [self mcpReadResource:uri];
        if (result[@"__rpc_error"]) {
            [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32602, result[@"__rpc_error"]) version:version];
            return;
        }
    } else if ([method isEqualToString:@"prompts/list"]) {
        result = @{@"prompts": [self mcpPrompts]};
    } else if ([method isEqualToString:@"prompts/get"]) {
        NSString *name = [params[@"name"] isKindOfClass:NSString.class] ? params[@"name"] : nil;
        NSDictionary *arguments = [params[@"arguments"] isKindOfClass:NSDictionary.class] ? params[@"arguments"] : @{};
        if (!name || (params[@"arguments"] && ![params[@"arguments"] isKindOfClass:NSDictionary.class])) {
            [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32602, @"Invalid prompts/get parameters") version:version];
            return;
        }
        result = [self mcpGetPrompt:name arguments:arguments];
        if ([result[@"isError"] boolValue]) {
            [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32602, result[@"error"] ?: @"Invalid prompt") version:version];
            return;
        }
    } else if ([method isEqualToString:@"completion/complete"]) {
        result = [self mcpComplete:params];
    } else if ([method isEqualToString:@"tools/call"]) {
        NSString *name = [params[@"name"] isKindOfClass:NSString.class] ? params[@"name"] : nil;
        NSDictionary *arguments = [params[@"arguments"] isKindOfClass:NSDictionary.class] ? params[@"arguments"] : @{};
        if (!name || (params[@"arguments"] && ![params[@"arguments"] isKindOfClass:NSDictionary.class])) {
            [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32602, @"Invalid tools/call parameters") version:version];
            return;
        }
        NSArray *knownNames = [[self mcpTools] valueForKey:@"name"];
        if (![knownNames containsObject:name]) {
            [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32602, @"Unknown tool") version:version];
            return;
        }
        result = [self mcpToolCall:name arguments:arguments];
    } else {
        [self respondMCP:fd status:200 object:WQWebMCPRPCError(requestID, -32601, @"Method not found") version:version];
        return;
    }
    [self respondMCP:fd status:200 object:@{@"jsonrpc": @"2.0", @"id": requestID, @"result": result ?: @{}} version:version];
}

- (NSArray<NSDictionary *> *)mcpResources
{
    NSString *error = nil;
    NSArray<WQWebItem *> *items = [self itemsIn:_root components:@[] error:&error];
    if (!items) return @[];
    NSMutableArray *resources = [NSMutableArray new];
    for (WQWebItem *item in items) {
        if (!item.isDir && !item.isLink) {
            NSString *uri = [NSString stringWithFormat:@"wqfile://shared/%@", WQWebEncodePath(@[item.name])];
            UTType *type = [UTType typeWithFilenameExtension:item.name.pathExtension];
            [resources addObject:@{@"uri": uri, @"name": item.name,
                                   @"description": @"File in the selected shared folder.",
                                   @"mimeType": type.preferredMIMEType ?: @"application/octet-stream"}];
        }
    }
    return resources;
}

- (NSDictionary *)mcpReadResource:(NSString *)uri
{
    NSURLComponents *url = [NSURLComponents componentsWithString:uri];
    if (![url.scheme.lowercaseString isEqualToString:@"wqfile"] || ![url.host.lowercaseString isEqualToString:@"shared"] ||
        url.user.length || url.password.length || url.port || url.query || url.fragment ||
        ![url.percentEncodedPath hasPrefix:@"/"])
        return @{@"__rpc_error": @"Unsupported or invalid resource URI"};
    NSString *encoded = [url.percentEncodedPath substringFromIndex:1];
    NSArray<NSString *> *components = WQWebPathComponents(encoded);
    if (!components.count) return @{@"__rpc_error": @"A resource URI must identify a file"};
    struct stat expected;
    NSString *path = [self resolve:components stat:&expected];
    if (!path || !S_ISREG(expected.st_mode)) return @{@"__rpc_error": @"Resource is not a regular file in the selected shared folder"};
    int fd = [self mcpOpenRegularPath:path expected:&expected];
    struct stat opened;
    if (fd < 0 || fstat(fd, &opened) != 0 || opened.st_size < 0) {
        if (fd >= 0) close(fd);
        return @{@"__rpc_error": @"The resource changed or could not be opened"};
    }
    NSUInteger length = (NSUInteger)MIN((unsigned long long)opened.st_size, (unsigned long long)kWQWebMCPMaxRead);
    NSMutableData *data = [NSMutableData dataWithLength:length];
    NSUInteger count = 0;
    BOOL failed = NO;
    while (count < length) {
        ssize_t n = pread(fd, (uint8_t *)data.mutableBytes + count, length - count, (off_t)count);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) { failed = YES; break; }
        if (n == 0) break;
        count += (NSUInteger)n;
    }
    [data setLength:count];
    struct stat after;
    BOOL inside = !failed && fstat(fd, &after) == 0 && after.st_dev == opened.st_dev &&
        after.st_ino == opened.st_ino && [self isInsideShared:fd];
    close(fd);
    if (!inside) return @{@"__rpc_error": @"The resource changed or is no longer inside the shared folder"};
    NSString *canonicalURI = [NSString stringWithFormat:@"wqfile://shared/%@", WQWebEncodePath(components)];
    NSString *text = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding];
    if (text) return @{@"contents": @[@{@"uri": canonicalURI, @"mimeType": @"text/plain", @"text": text}]};
    return @{@"contents": @[@{@"uri": canonicalURI, @"mimeType": @"application/octet-stream",
                              @"blob": [data base64EncodedStringWithOptions:0]}]};
}

- (NSArray<NSDictionary *> *)mcpPrompts
{
    return @[@{@"name": @"manage_shared_files", @"title": @"Manage shared files",
               @"description": @"Help the user inspect and manage files in the folder they shared from WQ Files.",
               @"arguments": @[@{@"name": @"task", @"description": @"What the user wants done.", @"required": @YES}]}];
}

- (NSDictionary *)mcpGetPrompt:(NSString *)name arguments:(NSDictionary *)arguments
{
    if (![name isEqualToString:@"manage_shared_files"]) return @{@"isError": @YES, @"error": @"Unknown prompt"};
    NSString *task = [arguments[@"task"] isKindOfClass:NSString.class] ? arguments[@"task"] : nil;
    if (!task.length) return @{@"isError": @YES, @"error": @"The task argument is required"};
    return @{@"description": @"File-management guidance scoped to the user's selected folder.",
             @"messages": @[@{@"role": @"user", @"content": @{
                 @"type": @"text",
                 @"text": [NSString stringWithFormat:@"Help with this file task: %@\n\nUse list_allowed_directories to confirm scope, search_files for recursive name searches, and list_directory/read_file/get_file_info or file resources to inspect items. All paths must remain relative to the selected shared folder. Never claim success unless a tool confirms it. File-changing tools require the user to enable Allow MCP Changes in WQ Files; deletes also follow the app's Allow Deleting setting and are backed up. Avoid large reads; use read_file offsets. The WQ Files server does not expose paths outside the selected shared folder.", task]} }]};
}

- (NSDictionary *)mcpComplete:(NSDictionary *)params
{
    NSDictionary *reference = [params[@"ref"] isKindOfClass:NSDictionary.class] ? params[@"ref"] : @{};
    NSDictionary *argument = [params[@"argument"] isKindOfClass:NSDictionary.class] ? params[@"argument"] : @{};
    NSString *uriTemplate = [reference[@"uri"] isKindOfClass:NSString.class] ? reference[@"uri"] : nil;
    NSString *argumentName = [argument[@"name"] isKindOfClass:NSString.class] ? argument[@"name"] : nil;
    NSString *prefix = [argument[@"value"] isKindOfClass:NSString.class] ? argument[@"value"] : @"";
    if (![uriTemplate isEqualToString:@"wqfile://shared/{path}"] || ![argumentName isEqualToString:@"path"])
        return @{@"completion": @{@"values": @[], @"total": @0, @"hasMore": @NO}};
    NSRange slash = [prefix rangeOfString:@"/" options:NSBackwardsSearch];
    NSString *parentText = slash.location == NSNotFound ? @"" : [prefix substringToIndex:slash.location];
    NSString *leafPrefix = slash.location == NSNotFound ? prefix : [prefix substringFromIndex:slash.location + 1];
    NSArray *components = WQWebMCPPathComponents(parentText);
    struct stat st;
    NSString *directory = components ? [self resolve:components stat:&st] : nil;
    if (!directory || !S_ISDIR(st.st_mode)) return @{@"completion": @{@"values": @[], @"total": @0, @"hasMore": @NO}};
    NSString *error = nil;
    NSArray<NSString *> *names = [self listShared:directory expected:&st error:&error];
    NSMutableArray *values = [NSMutableArray new];
    NSUInteger total = 0;
    for (NSString *name in names) {
        if ([name.lowercaseString hasPrefix:leafPrefix.lowercaseString]) {
            total++;
            NSString *value = parentText.length ? [[parentText stringByAppendingPathComponent:name] copy] : name;
            if (values.count < 100) [values addObject:value];
        }
    }
    return @{@"completion": @{@"values": values, @"total": @(total), @"hasMore": @(total > values.count)}};
}

- (NSArray<NSDictionary *> *)mcpTools
{
    NSDictionary *(^property)(NSString *, NSString *) = ^NSDictionary *(NSString *type, NSString *description) {
        return @{@"type": type, @"description": description};
    };
    NSDictionary *(^tool)(NSString *, NSString *, NSDictionary *, NSArray *, BOOL, BOOL) =
    ^NSDictionary *(NSString *name, NSString *description, NSDictionary *properties, NSArray *required, BOOL readOnly, BOOL destructive) {
        return @{@"name": name, @"description": description,
                 @"inputSchema": @{@"type": @"object", @"properties": properties, @"required": required, @"additionalProperties": @NO},
                 @"annotations": @{@"readOnlyHint": @(readOnly), @"destructiveHint": @(destructive),
                                  @"idempotentHint": @(readOnly), @"openWorldHint": @NO}};
    };
    return @[
        tool(@"list_allowed_directories", @"Returns the single folder shared by the user. All paths accepted by other tools are relative to it.", @{}, @[], YES, NO),
        tool(@"list_directory", @"List immediate child files and folders. Omit path or use . for the shared folder.", @{@"path": property(@"string", @"Relative folder path.")}, @[], YES, NO),
        tool(@"search_files", @"Search file and folder names recursively beneath a folder in the selected shared root. Results are bounded; narrow the path or query if truncated.", @{
            @"query": property(@"string", @"Case-insensitive substring to find in each relative path."),
            @"path": property(@"string", @"Optional relative folder to search; defaults to the shared root."),
            @"max_results": property(@"integer", @"Optional result cap from 1 to 500; default 100.")
        }, @[@"query"], YES, NO),
        tool(@"read_file", @"Read a regular file as UTF-8 text or base64. Reads at most 512 KiB; use offset and length to read a larger file in chunks.", @{
            @"path": property(@"string", @"Relative file path."), @"offset": property(@"integer", @"Byte offset (default 0)."),
            @"length": property(@"integer", @"Bytes to read (maximum 524288; default 262144).")
        }, @[@"path"], YES, NO),
        tool(@"get_file_info", @"Return the type, size, and modification time of a file or folder.", @{@"path": property(@"string", @"Relative file or folder path.")}, @[@"path"], YES, NO),
        tool(@"write_file", @"Create a new regular file or replace an existing regular file (the previous version is backed up). Requires Allow MCP Changes.", @{
            @"path": property(@"string", @"Relative destination file path."), @"content": property(@"string", @"UTF-8 text or base64-encoded bytes."),
            @"encoding": property(@"string", @"Optional: utf8 (default) or base64.")
        }, @[@"path", @"content"], NO, NO),
        tool(@"create_directory", @"Create one new folder. Requires Allow MCP Changes.", @{@"path": property(@"string", @"Relative new folder path.")}, @[@"path"], NO, NO),
        tool(@"move_file", @"Move a file or folder into an existing destination folder without replacing any item. Requires Allow MCP Changes.", @{
            @"source": property(@"string", @"Relative source path."), @"destination_directory": property(@"string", @"Relative existing destination folder.")
        }, @[@"source", @"destination_directory"], NO, NO),
        tool(@"copy_file", @"Copy a file or folder into an existing folder. Existing names are preserved by choosing a free numbered name; SQLite safety rules apply. Requires Allow MCP Changes.", @{
            @"source": property(@"string", @"Relative source path."), @"destination_directory": property(@"string", @"Relative existing destination folder.")
        }, @[@"source", @"destination_directory"], NO, NO),
        tool(@"rename_file", @"Rename a file or folder without replacing any item. Requires Allow MCP Changes.", @{
            @"path": property(@"string", @"Relative source path."), @"new_name": property(@"string", @"New single-component name.")
        }, @[@"path", @"new_name"], NO, NO),
        tool(@"set_file_locked", @"Set or clear the immutable lock on a regular file. iOS or file ownership may refuse the operation. Requires Allow MCP Changes.", @{
            @"path": property(@"string", @"Relative regular-file path."), @"locked": property(@"boolean", @"Whether to lock the file.")
        }, @[@"path", @"locked"], NO, NO),
        tool(@"set_permissions", @"Set the rwx permission bits (0–511 decimal, equivalent to 0000–0777 octal). Only the owner or root can change them. Requires Allow MCP Changes.", @{
            @"path": property(@"string", @"Relative regular-file or folder path."), @"mode": property(@"integer", @"Permission bits from 0 to 511 decimal.")
        }, @[@"path", @"mode"], NO, NO),
        tool(@"delete_file", @"Delete a regular file (backed up) or an empty folder. Requires Allow MCP Changes and the WQ Files Allow Deleting setting.", @{
            @"path": property(@"string", @"Relative file or empty folder path.")
        }, @[@"path"], NO, YES),
        tool(@"delete_folder", @"Recursively delete a folder. Every regular file is backed up together in File Backups, so it can be restored. Requires Allow MCP Changes and Allow Deleting.", @{
            @"path": property(@"string", @"Relative folder path.")
        }, @[@"path"], NO, YES),
        tool(@"list_recently_deleted", @"List recently deleted files within the selected shared folder that can be restored.", @{}, @[], YES, NO),
        tool(@"restore_deleted", @"Restore a recently deleted file to its original path if that path is still free. Requires Allow MCP Changes.", @{
            @"path": property(@"string", @"Relative original path shown by list_recently_deleted.")
        }, @[@"path"], NO, NO),
    ];
}

- (NSDictionary *)mcpToolCall:(NSString *)name arguments:(NSDictionary *)arguments
{
    NSDictionary *(^success)(NSString *, NSDictionary *) = ^NSDictionary *(NSString *text, NSDictionary *data) {
        return @{@"content": @[@{@"type": @"text", @"text": text}], @"structuredContent": data ?: @{}};
    };
    NSDictionary *(^failure)(NSString *) = ^NSDictionary *(NSString *text) {
        return @{@"content": @[@{@"type": @"text", @"text": text ?: @"Operation failed"}], @"isError": @YES};
    };
    NSString *(^stringArg)(NSString *, BOOL) = ^NSString *(NSString *key, BOOL required) {
        id value = arguments[key];
        if ([value isKindOfClass:NSString.class] && [value length]) return value;
        return required ? nil : @"";
    };
    NSArray<NSString *> *(^componentsFor)(NSString *, BOOL) = ^NSArray<NSString *> *(NSString *value, BOOL allowRoot) {
        NSArray *components = WQWebMCPPathComponents(value ?: @"");
        return components && (allowRoot || components.count) ? components : nil;
    };
    NSString *(^resolve)(NSArray<NSString *> *, struct stat *) = ^NSString *(NSArray<NSString *> *components, struct stat *st) {
        return [self resolve:components stat:st];
    };
    NSString *(^errorPath)(void) = ^NSString *{ return @"Invalid, unavailable, or out-of-shared-folder path"; };
    BOOL writesAllowed = self.allowMCPWrites && !self->_entries;

    if ([name isEqualToString:@"list_allowed_directories"]) {
        NSMutableArray *roots = [NSMutableArray arrayWithObject:@{@"path": @".", @"name": self->_title ?: @"Shared folder"}];
        return success(@"Only the selected shared folder is available.", @{@"directories": roots});
    }
    if ([name isEqualToString:@"search_files"]) {
        NSString *query = stringArg(@"query", YES);
        NSString *relative = stringArg(@"path", NO);
        if (!query) return failure(@"query is required");
        NSArray *baseComponents = relative ? componentsFor(relative, YES) : nil;
        struct stat baseStat;
        NSString *base = baseComponents ? resolve(baseComponents, &baseStat) : nil;
        if (!base || !S_ISDIR(baseStat.st_mode)) return failure(errorPath());
        NSUInteger limit = 100;
        id maxValue = arguments[@"max_results"];
        if (maxValue) {
            if (![maxValue isKindOfClass:NSNumber.class] || CFGetTypeID((__bridge CFTypeRef)maxValue) == CFBooleanGetTypeID() ||
                [maxValue doubleValue] < 1 || [maxValue doubleValue] > 500 ||
                floor([maxValue doubleValue]) != [maxValue doubleValue])
                return failure(@"max_results must be an integer from 1 to 500");
            limit = [maxValue unsignedIntegerValue];
        }
        NSString *needle = query.lowercaseString;
        NSMutableArray<NSArray<NSString *> *> *pending = [NSMutableArray arrayWithObject:baseComponents];
        NSMutableArray<NSDictionary *> *matches = [NSMutableArray new];
        NSUInteger visited = 0;
        const NSUInteger directoryLimit = 10000, depthLimit = 64;
        BOOL limited = NO, unreadable = NO;
        while (pending.count && matches.count < limit && visited < directoryLimit) {
            NSArray<NSString *> *components = pending.lastObject;
            [pending removeLastObject];
            if (components.count > depthLimit) { limited = YES; continue; }
            struct stat folderStat;
            NSString *folder = resolve(components, &folderStat);
            if (!folder || !S_ISDIR(folderStat.st_mode)) { unreadable = YES; continue; }
            NSString *listError = nil;
            NSArray<WQWebItem *> *items = [self itemsIn:folder components:components error:&listError];
            if (!items) { unreadable = YES; continue; }
            visited++;
            for (NSUInteger index = 0; index < items.count; index++) {
                WQWebItem *item = items[index];
                if (item.isLink) continue;
                NSArray *childComponents = [components arrayByAddingObject:item.name];
                NSString *childRelative = [childComponents componentsJoinedByString:@"/"];
                if (item.isDir) [pending addObject:childComponents];
                if ([childRelative.lowercaseString containsString:needle]) {
                    [matches addObject:@{@"path": childRelative, @"type": item.isDir ? @"directory" : @"file", @"size": @(item.size)}];
                    if (matches.count >= limit) { limited = pending.count > 0 || index + 1 < items.count; break; }
                }
            }
        }
        if (pending.count || visited >= directoryLimit) limited = YES;
        return success([NSString stringWithFormat:@"Found %lu match(es)%@%@", (unsigned long)matches.count,
                        limited ? @"; results are limited, refine the query or search path." : @".",
                        unreadable ? @" Some folders could not be searched." : @""],
                       @{@"path": relative.length ? relative : @".", @"matches": matches, @"truncated": @(limited),
                         @"someFoldersUnreadable": @(unreadable)});
    }
    if ([name isEqualToString:@"list_directory"]) {
        NSString *relative = stringArg(@"path", NO);
        NSArray *components = relative ? componentsFor(relative, YES) : nil;
        struct stat st;
        NSString *path = components ? resolve(components, &st) : nil;
        if (!path || !S_ISDIR(st.st_mode)) return failure(errorPath());
        NSString *error = nil;
        NSArray<WQWebItem *> *items = [self itemsIn:path components:components error:&error];
        if (!items) return failure(error ?: @"The folder could not be listed");
        NSMutableArray *entries = [NSMutableArray new];
        for (WQWebItem *item in items) {
            [entries addObject:@{@"name": item.name, @"path": [([components arrayByAddingObject:item.name] componentsJoinedByString:@"/") copy],
                                 @"type": item.isLink ? @"link" : (item.isDir ? @"directory" : @"file"),
                                 @"size": @(item.size), @"modified": @([item.modified timeIntervalSince1970]),
                                 @"readable": @(item.readable)}];
        }
        return success([NSString stringWithFormat:@"%lu item(s)", (unsigned long)entries.count], @{@"path": relative.length ? relative : @".", @"entries": entries});
    }
    if ([name isEqualToString:@"read_file"]) {
        NSString *relative = stringArg(@"path", YES);
        NSArray *components = relative ? componentsFor(relative, NO) : nil;
        struct stat st;
        NSString *path = components ? resolve(components, &st) : nil;
        if (!path || !S_ISREG(st.st_mode)) return failure(errorPath());
        unsigned long long offset = 0, length = 256 * 1024;
        for (NSString *key in @[@"offset", @"length"]) {
            id value = arguments[key];
            if (!value) continue;
            if (![value isKindOfClass:NSNumber.class] || CFGetTypeID((__bridge CFTypeRef)value) == CFBooleanGetTypeID() ||
                [value doubleValue] < 0 || [value doubleValue] > LLONG_MAX || floor([value doubleValue]) != [value doubleValue])
                return failure([NSString stringWithFormat:@"%@ must be a non-negative integer", key]);
            if ([key isEqualToString:@"offset"]) offset = [value unsignedLongLongValue];
            else length = [value unsignedLongLongValue];
        }
        if (length > kWQWebMCPMaxRead || offset > (unsigned long long)st.st_size)
            return failure(@"Offset must be within the file and length must not exceed 524288 bytes");
        int file = [self mcpOpenRegularPath:path expected:&st];
        struct stat opened;
        if (file < 0 || fstat(file, &opened) != 0 || offset > (unsigned long long)opened.st_size) {
            if (file >= 0) close(file);
            return failure(@"The file changed or is no longer inside the shared folder");
        }
        NSUInteger available = (NSUInteger)MIN(length, (unsigned long long)opened.st_size - offset);
        NSMutableData *data = [NSMutableData dataWithLength:available];
        NSUInteger readBytes = 0;
        BOOL readFailed = NO;
        while (readBytes < available) {
            ssize_t n = pread(file, (uint8_t *)data.mutableBytes + readBytes, available - readBytes, (off_t)(offset + readBytes));
            if (n < 0 && errno == EINTR) continue;
            if (n < 0) { readFailed = YES; break; }
            if (n == 0) break;
            readBytes += (NSUInteger)n;
        }
        [data setLength:readBytes];
        struct stat afterRead;
        BOOL stillShared = fstat(file, &afterRead) == 0 && afterRead.st_dev == opened.st_dev &&
            afterRead.st_ino == opened.st_ino && [self isInsideShared:file];
        close(file);
        if (readFailed || !stillShared) return failure(@"The file changed or is no longer inside the shared folder");
        opened = afterRead;
        NSString *text = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding];
        NSString *encoding = text ? @"utf8" : @"base64";
        NSString *content = text ?: [data base64EncodedStringWithOptions:0];
        unsigned long long next = offset + data.length;
        BOOL truncated = next < (unsigned long long)opened.st_size;
        NSDictionary *output = @{@"path": relative, @"encoding": encoding, @"content": content, @"size": @((unsigned long long)opened.st_size),
                                 @"offset": @(offset), @"nextOffset": @(next), @"truncated": @(truncated)};
        return success([NSString stringWithFormat:@"Read %lu bytes (%@)%@", (unsigned long)data.length, encoding, truncated ? @"; read again at nextOffset for more." : @"."], output);
    }
    if ([name isEqualToString:@"get_file_info"]) {
        NSString *relative = stringArg(@"path", YES);
        NSArray *components = relative ? componentsFor(relative, NO) : nil;
        struct stat st;
        NSString *path = components ? resolve(components, &st) : nil;
        if (!path) return failure(errorPath());
        int item = -1;
        if (S_ISREG(st.st_mode)) item = [self mcpOpenRegularPath:path expected:&st];
        else if (S_ISDIR(st.st_mode)) {
            item = open(path.fileSystemRepresentation, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
            if (item < 0 && (errno == EACCES || errno == EPERM) && wq_grant(path))
                item = open(path.fileSystemRepresentation, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
            struct stat opened;
            if (item >= 0 && (fstat(item, &opened) != 0 || opened.st_dev != st.st_dev ||
                opened.st_ino != st.st_ino || ![self isInsideShared:item])) { close(item); item = -1; }
        }
        if (item < 0 || fstat(item, &st) != 0) {
            if (item >= 0) close(item);
            return failure(@"The item changed or is no longer inside the shared folder");
        }
        NSString *type = S_ISREG(st.st_mode) ? @"file" : (S_ISDIR(st.st_mode) ? @"directory" : (S_ISLNK(st.st_mode) ? @"link" : @"other"));
        NSDictionary *info = @{@"path": relative, @"type": type, @"size": @((unsigned long long)st.st_size),
                               @"modified": @((double)st.st_mtimespec.tv_sec + (double)st.st_mtimespec.tv_nsec / 1e9),
                               @"readable": @(wq_stat_readable(&st))};
        close(item);
        return success([NSString stringWithFormat:@"%@ (%@, %llu bytes)", relative, type, (unsigned long long)st.st_size], info);
    }
    if ([name isEqualToString:@"list_recently_deleted"]) {
        if (self->_entries) return success(@"Recently Deleted is available only when sharing one folder, not a virtual container root.", @{@"items": @[]});
        NSString *problem = nil;
        NSArray<WQDeletedItem *> *deleted = wq_recently_deleted_checked(&problem);
        if (!deleted) return failure(problem ?: @"Recently Deleted could not be read");
        NSString *root = WQWebRealPath(self->_root);
        NSString *prefix = [root hasSuffix:@"/"] ? root : [root stringByAppendingString:@"/"];
        NSMutableArray *items = [NSMutableArray new];
        for (WQDeletedItem *item in deleted) {
            NSString *original = WQWebRealPath(item.originalPath);
            if (![original hasPrefix:prefix]) continue;
            [items addObject:@{@"path": [original substringFromIndex:prefix.length], @"date": @([item.date timeIntervalSince1970]),
                               @"size": @(item.size)}];
        }
        return success([NSString stringWithFormat:@"%lu restorable item(s)", (unsigned long)items.count], @{@"items": items});
    }

    if (!writesAllowed) return failure(self->_entries ? @"File changes are unavailable for this shared container root." : @"Enable Allow MCP Changes in the sharing screen before using file-change tools.");
    NSString *error = nil;
    if ([name isEqualToString:@"write_file"]) {
        NSString *relative = stringArg(@"path", YES);
        id contentValue = arguments[@"content"];
        if (!relative || ![contentValue isKindOfClass:NSString.class]) return failure(@"path and string content are required");
        NSString *content = contentValue;
        NSArray *components = componentsFor(relative, NO);
        if (!components) return failure(errorPath());
        NSString *encoding = stringArg(@"encoding", NO);
        NSData *data = nil;
        if (!encoding.length || [encoding isEqualToString:@"utf8"]) data = [content dataUsingEncoding:NSUTF8StringEncoding];
        else if ([encoding isEqualToString:@"base64"]) {
            data = [[NSData alloc] initWithBase64EncodedString:content options:0];
            if (!data || ![[data base64EncodedStringWithOptions:0] isEqualToString:content]) data = nil;
        } else return failure(@"encoding must be utf8 or base64");
        if (!data || data.length > kWQWebMCPMaxWrite) return failure(@"Invalid content or file exceeds the 2 MiB MCP write limit");
        NSArray *parentComponents = [components subarrayWithRange:NSMakeRange(0, components.count - 1)];
        struct stat parentStat, currentStat;
        NSString *parent = resolve(parentComponents, &parentStat);
        if (!parent || !S_ISDIR(parentStat.st_mode)) return failure(errorPath());
        NSString *target = [parent stringByAppendingPathComponent:components.lastObject];
        BOOL existed = wq_stat(target, &currentStat);
        if (existed && !S_ISREG(currentStat.st_mode)) return failure(@"The destination is not a regular file");
        BOOL ok = existed ? wq_write(target, data, &error) : wq_create_file(target, data, &error);
        if (!ok) return failure(error ?: @"The file could not be written");
        return success(existed ? @"File replaced; previous contents are in File Backups." : @"File created.",
                       @{@"path": relative, @"bytesWritten": @(data.length), @"replaced": @(existed)});
    }
    if ([name isEqualToString:@"create_directory"]) {
        NSString *relative = stringArg(@"path", YES);
        NSArray *components = relative ? componentsFor(relative, NO) : nil;
        if (!components) return failure(errorPath());
        NSArray *parentComponents = [components subarrayWithRange:NSMakeRange(0, components.count - 1)];
        struct stat st;
        NSString *parent = resolve(parentComponents, &st);
        if (!parent || !S_ISDIR(st.st_mode)) return failure(errorPath());
        NSString *target = [parent stringByAppendingPathComponent:components.lastObject];
        if (!wq_create_dir(target, &error)) return failure(error ?: @"The folder could not be created");
        return success(@"Folder created.", @{@"path": relative});
    }
    if ([name isEqualToString:@"move_file"]) {
        NSString *source = stringArg(@"source", YES), *destination = stringArg(@"destination_directory", YES);
        NSArray *sourceComponents = source ? componentsFor(source, NO) : nil;
        NSArray *destinationComponents = destination ? componentsFor(destination, YES) : nil;
        struct stat sourceStat, destinationStat;
        NSString *sourcePath = sourceComponents ? resolve(sourceComponents, &sourceStat) : nil;
        NSString *destinationPath = destinationComponents ? resolve(destinationComponents, &destinationStat) : nil;
        if (!sourcePath || !destinationPath || !S_ISDIR(destinationStat.st_mode)) return failure(errorPath());
        if (!wq_move(sourcePath, destinationPath, &error)) return failure(error ?: @"The item could not be moved");
        return success(@"Item moved.", @{@"source": source, @"destination_directory": destination});
    }
    if ([name isEqualToString:@"copy_file"]) {
        NSString *source = stringArg(@"source", YES), *destination = stringArg(@"destination_directory", YES);
        NSArray *sourceComponents = source ? componentsFor(source, NO) : nil;
        NSArray *destinationComponents = destination ? componentsFor(destination, YES) : nil;
        struct stat sourceStat, destinationStat;
        NSString *sourcePath = sourceComponents ? resolve(sourceComponents, &sourceStat) : nil;
        NSString *destinationPath = destinationComponents ? resolve(destinationComponents, &destinationStat) : nil;
        if (!sourcePath || !destinationPath || !S_ISDIR(destinationStat.st_mode) ||
            (!S_ISREG(sourceStat.st_mode) && !S_ISDIR(sourceStat.st_mode)))
            return failure(errorPath());
        NSArray *before = wq_list(destinationPath, &error);
        if (!before) return failure(error ?: @"The destination folder could not be listed");
        NSDictionary *identity = wq_identity_for_stat(&sourceStat);
        if (wq_copy_batch(@[sourcePath], @[identity], destinationPath, nil, &error) != 0)
            return failure(error ?: @"The item could not be copied");
        NSMutableSet *prior = [NSMutableSet new];
        for (NSString *entry in before) [prior addObject:entry.lowercaseString];
        NSArray *after = wq_list(destinationPath, &error);
        NSMutableArray *created = [NSMutableArray new];
        for (NSString *entry in after) if (![prior containsObject:entry.lowercaseString]) [created addObject:entry];
        return success(@"Item copied. Existing names are preserved; list the destination to see the collision-adjusted name.",
                       @{@"source": source, @"destination_directory": destination, @"created_names": created});
    }
    if ([name isEqualToString:@"rename_file"]) {
        NSString *relative = stringArg(@"path", YES), *newName = stringArg(@"new_name", YES);
        NSArray *components = relative ? componentsFor(relative, NO) : nil;
        NSArray *newComponents = newName ? componentsFor(newName, NO) : nil;
        struct stat st;
        NSString *path = components ? resolve(components, &st) : nil;
        if (!path || newComponents.count != 1) return failure(@"path and a valid single-component new_name are required");
        if (!wq_rename(path, newComponents[0], &error)) return failure(error ?: @"The item could not be renamed");
        return success(@"Item renamed.", @{@"path": relative, @"new_name": newComponents[0]});
    }
    if ([name isEqualToString:@"delete_file"]) {
        if (!wq_deleting_allowed()) return failure(@"Turn on Allow Deleting in WQ Files before deleting files.");
        NSString *relative = stringArg(@"path", YES);
        NSArray *components = relative ? componentsFor(relative, NO) : nil;
        struct stat st;
        NSString *path = components ? resolve(components, &st) : nil;
        if (!path || (!S_ISREG(st.st_mode) && !S_ISDIR(st.st_mode))) return failure(errorPath());
        if (!wq_delete(path, &error)) return failure(error ?: @"The item could not be deleted");
        return success(@"Item deleted; files are kept in File Backups. Folders must be empty.", @{@"path": relative});
    }
    if ([name isEqualToString:@"delete_folder"]) {
        if (!wq_deleting_allowed()) return failure(@"Turn on Allow Deleting in WQ Files before deleting folders.");
        NSString *relative = stringArg(@"path", YES);
        NSArray *components = relative ? componentsFor(relative, NO) : nil;
        struct stat st;
        NSString *path = components ? resolve(components, &st) : nil;
        if (!path || !S_ISDIR(st.st_mode)) return failure(errorPath());
        NSUInteger deleted = 0;
        NSString *backup = nil;
        NSDictionary *identity = wq_identity_for_stat(&st);
        if (!wq_delete_tree_expecting(path, identity, nil, nil, &deleted, &backup, &error))
            return failure(error ?: @"The folder could not be deleted");
        return success(@"Folder deleted. Its files are backed up together in File Backups.",
                       @{@"path": relative, @"filesBackedUp": @(deleted)});
    }
    if ([name isEqualToString:@"set_file_locked"]) {
        NSString *relative = stringArg(@"path", YES);
        id lockedValue = arguments[@"locked"];
        if (!relative || ![lockedValue isKindOfClass:NSNumber.class] ||
            CFGetTypeID((__bridge CFTypeRef)lockedValue) != CFBooleanGetTypeID())
            return failure(@"path and boolean locked are required");
        NSArray *components = componentsFor(relative, NO);
        struct stat st;
        NSString *path = components ? resolve(components, &st) : nil;
        if (!path || !S_ISREG(st.st_mode)) return failure(@"Locking is available for regular files only");
        if (!wq_set_locked_expecting(path, [lockedValue boolValue], wq_identity_for_stat(&st), &error))
            return failure(error ?: @"The file lock could not be changed");
        return success([lockedValue boolValue] ? @"File locked." : @"File unlocked.", @{@"path": relative, @"locked": lockedValue});
    }
    if ([name isEqualToString:@"set_permissions"]) {
        NSString *relative = stringArg(@"path", YES);
        id modeValue = arguments[@"mode"];
        if (!relative || ![modeValue isKindOfClass:NSNumber.class] ||
            CFGetTypeID((__bridge CFTypeRef)modeValue) == CFBooleanGetTypeID() ||
            [modeValue doubleValue] < 0 || [modeValue doubleValue] > 0777 ||
            floor([modeValue doubleValue]) != [modeValue doubleValue])
            return failure(@"path and integer mode from 0 to 511 are required");
        NSArray *components = componentsFor(relative, NO);
        struct stat st;
        NSString *path = components ? resolve(components, &st) : nil;
        if (!path || (!S_ISREG(st.st_mode) && !S_ISDIR(st.st_mode))) return failure(errorPath());
        if (!wq_chmod_expecting(path, (mode_t)[modeValue unsignedIntValue], wq_identity_for_stat(&st), &error))
            return failure(error ?: @"Permissions could not be changed");
        return success(@"Permissions changed.", @{@"path": relative, @"mode": modeValue});
    }
    if ([name isEqualToString:@"restore_deleted"]) {
        if (self->_entries) return failure(@"Restore Recently Deleted is available only when sharing one folder.");
        NSString *relative = stringArg(@"path", YES);
        NSArray *components = relative ? componentsFor(relative, NO) : nil;
        if (!components) return failure(errorPath());
        NSString *target = [self->_root stringByAppendingPathComponent:[components componentsJoinedByString:@"/"]];
        NSString *problem = nil;
        NSArray<WQDeletedItem *> *deleted = wq_recently_deleted_checked(&problem);
        if (!deleted) return failure(problem ?: @"Recently Deleted could not be read");
        NSString *normalizedTarget = WQWebRealPath(target);
        NSString *root = WQWebRealPath(self->_root);
        NSString *prefix = [root hasSuffix:@"/"] ? root : [root stringByAppendingString:@"/"];
        if (![normalizedTarget hasPrefix:prefix]) return failure(errorPath());
        WQDeletedItem *match = nil;
        for (WQDeletedItem *item in deleted) if ([WQWebRealPath(item.originalPath) isEqualToString:normalizedTarget]) { match = item; break; }
        if (!match) return failure(@"No restorable item with that original path was found");
        if (!wq_restore_deleted(match, &error)) return failure(error ?: @"The item could not be restored");
        return success(@"File restored to its original path.", @{@"path": relative});
    }
    return failure(@"Unknown tool");
}

#pragma mark Uploads

// Whether an upload of `declared` bytes to `target` (/upload/<folder>/<name>)
// may start: 0 with the folder, its components and the name, or the HTTP
// status to refuse it with and the reason. Shared by the page's check before
// it sends a file and by the upload itself, so a refusal reaches the browser
// as text before gigabytes are sent for nothing.
- (int)checkUpload:(NSString *)target length:(unsigned long long)declared headers:(NSDictionary<NSString *, NSString *> *)headers
               dir:(NSString **)dirOut components:(NSArray<NSString *> **)componentsOut name:(NSString **)nameOut
           message:(NSString **)message
{
    NSRange q = [target rangeOfString:@"?"];
    if (q.location != NSNotFound) target = [target substringToIndex:q.location];
    if (!self.allowUploads) { *message = WQLocalized(@"Uploads are off."); return 403; }
    if (![headers[@"x-wq-upload"] isEqualToString:@"1"] || ![target hasPrefix:@"/upload/"]) { *message = @"Forbidden"; return 403; }
    NSArray<NSString *> *components = WQWebPathComponents([target substringFromIndex:8]);
    NSString *name = components.lastObject;
    if (!name.length || strlen(name.fileSystemRepresentation) > 255) { *message = WQLocalized(@"Not found."); return 400; }
    NSArray<NSString *> *dirComponents = [components subarrayWithRange:NSMakeRange(0, components.count - 1)];
    struct stat st;
    NSString *dir = (!dirComponents.count && _entries) ? nil : [self resolve:dirComponents stat:&st];   // not into a container root
    if (!dir || !S_ISDIR(st.st_mode)) { *message = WQLocalized(@"Not found."); return 404; }
    if (declared > (unsigned long long)LLONG_MAX) { *message = @"Bad Request"; return 400; }
    // Room for the upload twice (temporary copy, then next to its
    // destination) and a reserve, beside what uploads in progress hold.
    struct statfs fs;
    if (statfs(NSTemporaryDirectory().fileSystemRepresentation, &fs) == 0) {
        unsigned long long available = (unsigned long long)fs.f_bavail * fs.f_bsize;
        NSLock *lock = WQWebSpaceLock();
        [lock lock];
        unsigned long long unreserved = available > gWQWebReserved ? available - gWQWebReserved : 0;
        [lock unlock];
        if (!WQWebUploadFits(declared, unreserved)) { *message = WQLocalized(@"Not enough space on this device."); return 507; }
    }
    if ([headers[@"x-wq-replace"] isEqualToString:@"1"] && !self.replaceExisting) {
        *message = WQLocalized(@"Replace Existing Files is off. Reload the page.");
        return 403;
    }
    // Only a check: a file that would be replaced leaves the guard to the
    // replace path, as the upload itself does.
    if (![headers[@"x-wq-replace"] isEqualToString:@"1"]) {
        NSString *sqliteRefusal = wq_sqlite_import_refusal([dir stringByAppendingPathComponent:name], [NSSet set]);
        if (sqliteRefusal) { *message = sqliteRefusal; return 409; }
    }
    if (dirOut) *dirOut = dir;
    if (componentsOut) *componentsOut = dirComponents;
    if (nameOut) *nameOut = name;
    return 0;
}

// GET /upload/<folder>/<name> with X-WQ-Upload and X-WQ-Size: the page asks
// before each file, so "Not enough space" and the other refusals show as
// their reason instead of a dropped connection halfway through a big file.
- (void)answerUploadCheck:(int)fd target:(NSString *)target headers:(NSDictionary<NSString *, NSString *> *)headers
{
    unsigned long long size = 0;
    NSString *message = nil;
    int status = WQWebParseUnsigned(headers[@"x-wq-size"] ?: @"", &size)
        ? [self checkUpload:target length:size headers:headers dir:NULL components:NULL name:NULL message:&message]
        : 400;
    if (status == 400 && !message) message = @"Bad Request";
    [self respond:fd status:status ?: 200 type:@"text/plain; charset=utf-8"
             body:[(status ? message : @"OK") dataUsingEncoding:NSUTF8StringEncoding] head:NO extra:nil];
}

// Reads and drops the rest of a refused upload's body. Closing with bytes
// still coming makes the connection reset, and the browser then reports
// "network" instead of the answer it was sent.
- (void)discardBody:(int)fd remaining:(unsigned long long)remaining
{
    char *chunk = malloc(kWQWebChunk);
    while (chunk && remaining > 0 && !_stopped) {
        ssize_t n = recv(fd, chunk, (size_t)MIN((unsigned long long)kWQWebChunk, remaining), 0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        remaining -= (unsigned long long)n;
    }
    free(chunk);
}

// PUT /upload/<folder>/<name>, raw file bytes as the body. The page sends an
// X-WQ-Upload header: a custom header makes browsers ask first (CORS
// preflight, which this server never allows), so other web sites can't upload.
- (void)handleUpload:(int)fd target:(NSString *)target headers:(NSDictionary<NSString *, NSString *> *)headers early:(NSData *)early
{
    atomic_fetch_add(&_uploadsInFlight, 1);
    [self receiveUpload:fd target:target headers:headers early:early];
    atomic_fetch_sub(&_uploadsInFlight, 1);
}

- (void)receiveUpload:(int)fd target:(NSString *)target headers:(NSDictionary<NSString *, NSString *> *)headers early:(NSData *)early
{
    void (^reply)(int, NSString *) = ^(int status, NSString *text) {
        [self respond:fd status:status type:@"text/plain; charset=utf-8" body:[text dataUsingEncoding:NSUTF8StringEncoding] head:NO extra:nil];
    };
    NSString *lengthText = headers[@"content-length"];
    if (!lengthText.length || headers[@"transfer-encoding"]) { reply(411, @"Length Required"); return; }
    // Digits only, all of them: "12abc" or "-1" is not a length.
    unsigned long long declared = 0;
    if (!WQWebParseUnsigned(lengthText, &declared) || declared > (unsigned long long)LLONG_MAX) { reply(400, @"Bad Request"); return; }
    long long length = (long long)declared;
    unsigned long long unread = declared - MIN((unsigned long long)early.length, declared);
    // A refusal is answered, then the rest of the body is read, so the
    // browser shows the reason.
    void (^refuse)(int, NSString *) = ^(int status, NSString *text) {
        reply(status, text);
        [self discardBody:fd remaining:unread];
    };
    NSString *dir = nil, *name = nil, *refusal = nil;
    NSArray<NSString *> *dirComponents = nil;
    int refused = [self checkUpload:target length:declared headers:headers dir:&dir components:&dirComponents name:&name message:&refusal];
    if (refused) { refuse(refused, refusal); return; }
    // An upload is written to temporary storage and then copied next to its
    // destination: room for both, and a reserve, before a byte is read.
    // Uploads running at the same time each reserve their room, so two of
    // them can't both pass the check against the same free space.
    struct statfs fs;
    BOOL spaceKnown = statfs(NSTemporaryDirectory().fileSystemRepresentation, &fs) == 0;
    unsigned long long available = spaceKnown ? (unsigned long long)fs.f_bavail * fs.f_bsize : 0;
    unsigned long long reservation = declared > ULLONG_MAX / 2 ? ULLONG_MAX : declared * 2;
    if (spaceKnown && !WQWebReserveSpace(declared, reservation, available)) {
        refuse(507, WQLocalized(@"Not enough space on this device."));
        return;
    }
    if (!spaceKnown) reservation = 0;
    // Released however this request ends; by then the bytes are on disk (or gone).
    __attribute__((objc_precise_lifetime)) WQWebReservation *held = [[WQWebReservation alloc] initWithBytes:reservation];
    if ([headers[@"expect"].lowercaseString isEqualToString:@"100-continue"]) {
        static const char cont[] = "HTTP/1.1 100 Continue\r\n\r\n";
        WQWebSend(fd, cont, sizeof cont - 1);
    }
    NSString *temp = [NSTemporaryDirectory() stringByAppendingPathComponent:[@"WQUpload-" stringByAppendingString:NSUUID.UUID.UUIDString]];
    int out = open(temp.fileSystemRepresentation, O_WRONLY | O_CREAT | O_EXCL, 0600);
    if (out < 0) { refuse(500, @(strerror(errno))); return; }
    unsigned long long remaining = (unsigned long long)length;
    BOOL ok = YES;
    int writeError = 0;
    NSUInteger first = (NSUInteger)MIN((unsigned long long)early.length, remaining);
    if (first && write(out, early.bytes, first) != (ssize_t)first) { ok = NO; writeError = errno; }
    remaining -= first;
    char *chunk = malloc(kWQWebChunk);
    while (ok && remaining > 0 && !_stopped) {
        ssize_t n = recv(fd, chunk, (size_t)MIN((unsigned long long)kWQWebChunk, remaining), 0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) { ok = NO; break; }
        if (write(out, chunk, (size_t)n) != n) { ok = NO; writeError = errno; break; }
        remaining -= (unsigned long long)n;
    }
    free(chunk);
    close(out);
    if (!ok || remaining > 0 || _stopped) {
        unlink(temp.fileSystemRepresentation);
        if (writeError == ENOSPC) reply(507, WQLocalized(@"Not enough space on this device."));
        else if (writeError) reply(500, @(strerror(writeError)));
        if (writeError && !_stopped) [self discardBody:fd remaining:remaining];
        return;   // otherwise the browser went away
    }
    void (^succeeded)(NSString *, BOOL) = ^(NSString *finalName, BOOL replaced) {
        wq_log(@"wifi sharing: uploaded %@ (%lld bytes) to %@%@", finalName, length, dir, replaced ? @", replacing the old file" : @"");
        NSString *line = [NSString stringWithFormat:@"PUT %@", [[@"/" stringByAppendingString:[dirComponents componentsJoinedByString:@"/"]] stringByAppendingPathComponent:finalName]];
        void (^log)(NSString *) = self.requestHandler;
        if (log) dispatch_async(dispatch_get_main_queue(), ^{ log(line); });
        NSData *json = [NSJSONSerialization dataWithJSONObject:@{@"name": finalName, @"replaced": @(replaced)} options:0 error:nil];
        [self respond:fd status:201 type:@"application/json" body:json head:NO extra:nil];
    };
    // Replace Existing Files: the page asks for it (X-WQ-Replace, sent only by
    // a page shown while the switch was on) and the switch must still be on.
    // Only a regular file is replaced, in place and with a backup; a folder or
    // a link with that name leaves the upload to get a new name below. The
    // write runs outside the publish lock: one already started when Stop is
    // tapped finishes (or rolls back) rather than holding up Stop.
    if ([headers[@"x-wq-replace"] isEqualToString:@"1"]) {
        [_publishLock lock];
        BOOL permitted = !_stopped && self.allowUploads && self.replaceExisting;
        [_publishLock unlock];
        if (!permitted) {
            unlink(temp.fileSystemRepresentation);
            if (!_stopped) reply(403, WQLocalized(@"Replace Existing Files is off. Reload the page."));
            return;
        }
        BOOL replaceable = NO;
        NSString *replaceError = nil;
        BOOL replaced = wq_replace_file_from([dir stringByAppendingPathComponent:name], temp, &replaceable, &replaceError);
        if (replaceable) {
            unlink(temp.fileSystemRepresentation);
            if (!replaced) { reply(500, WQLocalizedFormat(@"Upload failed: %@", replaceError ?: @"?")); return; }
            succeeded(name, YES);
            return;
        }
    }
    // A -wal or -journal beside a database that is already here would be
    // read as part of it, as the app's own Import refuses.
    NSString *sqliteRefusal = wq_sqlite_import_refusal([dir stringByAppendingPathComponent:name], [NSSet set]);
    if (sqliteRefusal) {
        unlink(temp.fileSystemRepresentation);
        if (!_stopped) reply(409, sqliteRefusal);
        return;
    }
    // What an upload left behind when the app was killed in the middle of
    // it: such a file is hidden from every list, so nobody else removes it.
    // An hour old is no upload still being written.
    for (NSString *left in wq_list(dir, NULL) ?: @[]) {
        if (![left.lowercaseString hasPrefix:kWQUploadStagePrefix]) continue;
        NSString *stale = [dir stringByAppendingPathComponent:left];
        struct stat ls;
        if (lstat(stale.fileSystemRepresentation, &ls) == 0 && S_ISREG(ls.st_mode) && time(NULL) - ls.st_mtime > 3600 &&
            unlink(stale.fileSystemRepresentation) == 0)
            wq_log(@"wifi sharing: removed a leftover of an interrupted upload (%lld bytes)", (long long)ls.st_size);
    }
    // Stage the bytes on the destination volume outside the publish lock.
    // Only the final no-replace rename is serialized with Stop.
    NSString *stageName = [kWQUploadStagePrefix stringByAppendingString:NSUUID.UUID.UUIDString];
    NSString *stage = [dir stringByAppendingPathComponent:stageName];
    NSString *error = nil;
    BOOL staged = !_stopped && wq_create_file_from(stage, temp, &error);
    unlink(temp.fileSystemRepresentation);
    if (!staged) {
        if (!_stopped) reply(500, WQLocalizedFormat(@"Upload failed: %@", error ?: @"?"));
        return;
    }

    NSString *base = name.stringByDeletingPathExtension, *ext = name.pathExtension;
    NSString *finalName = nil;
    NSDictionary *identity = wq_item_identity(stage);
    // "name 2", "name 3"… up to 999, then a random suffix; the name part is
    // shortened when a suffix would make it longer than 255 bytes (DR-28).
    for (NSUInteger i = 1; identity && i <= 1000 && !finalName && !_stopped; i++) {
        NSString *candidate = i == 1 ? name
            : WQUploadCandidate(base, ext, i < 1000 ? [NSString stringWithFormat:@" %lu", (unsigned long)i]
                                                    : [@" " stringByAppendingString:[NSUUID.UUID.UUIDString substringToIndex:8]]);
        [_publishLock lock];
        BOOL permitted = !_stopped && self.allowUploads;
        BOOL published = permitted && wq_rename_expecting(stage, candidate, identity, &error);
        int publishError = errno;
        [_publishLock unlock];
        if (published) finalName = candidate;
        else if (!permitted || publishError != EEXIST) break;
    }
    // The stage name is our own random one; without an identity (it couldn't
    // be read) it is still removed rather than left behind.
    if (!finalName && (!identity || [identity isEqualToDictionary:wq_item_identity(stage)])) {
        if (unlink(stage.fileSystemRepresentation) != 0 && wq_grant(dir))
            unlink(stage.fileSystemRepresentation);
    }
    if (!finalName && _stopped) return;
    if (!finalName) { reply(500, WQLocalizedFormat(@"Upload failed: %@", error ?: @"?")); return; }
    succeeded(finalName, NO);
}

- (BOOL)authorized:(NSString *)header
{
    if (![header.lowercaseString hasPrefix:@"basic "]) return NO;
    NSData *given = [[NSData alloc] initWithBase64EncodedString:[header substringFromIndex:6]
                                                        options:NSDataBase64DecodingIgnoreUnknownCharacters];
    // Constant time, also for a wrong length: returning early told a guesser
    // how long the password is.
    const uint8_t *a = given.bytes, *b = _expectedAuth.bytes;
    NSUInteger expected = _expectedAuth.length;
    uint8_t diff = given.length == expected ? 0 : 1;
    for (NSUInteger i = 0; i < expected; i++) diff |= (i < given.length ? a[i] : 0) ^ b[i];
    return diff == 0 && expected > 0;
}

// Full path for components below the shared folder, or nil when something on
// the way is missing, a symbolic link, or (at the top of an enumerated
// container root) not one of the listed containers.
- (nullable NSString *)resolve:(NSArray<NSString *> *)components stat:(struct stat *)st
{
    NSString *current = _root;
    if (!wq_stat(current, st)) return nil;
    for (NSUInteger i = 0; i < components.count; i++) {
        if (!S_ISDIR(st->st_mode)) return nil;
        if (i == 0 && _entries) {
            WQWebEntry *entry = _entries[components[0]];
            if (!entry) return nil;
            current = entry.path;
            (void)wq_grant(current);
        } else {
            current = [current stringByAppendingPathComponent:components[i]];
        }
        if (!wq_stat(current, st) || S_ISLNK(st->st_mode)) return nil;
    }
    return current;
}

// Whether an open file or folder lies inside the shared folder. A path is
// checked when it is resolved; this binds what was actually opened to that
// check, so a folder on the way swapped for a link meanwhile can't lead
// outside.
- (BOOL)isInsideShared:(int)fd
{
    char buffer[PATH_MAX];
    if (fcntl(fd, F_GETPATH, buffer) != 0) return NO;
    NSString *real = @(buffer);
    if ([real hasPrefix:@"/var/"]) real = [@"/private" stringByAppendingString:real];
    for (NSString *root in _sharedRoots)
        if ([real isEqualToString:root] || [real hasPrefix:[root hasSuffix:@"/"] ? root : [root stringByAppendingString:@"/"]]) return YES;
    return NO;
}

// A folder's entries, read only when the folder opened at `path` is inside
// the shared folder and, when `expected` is given, is the object checked.
- (nullable NSArray<NSString *> *)listShared:(NSString *)path expected:(const struct stat *)expected error:(NSString **)error
{
    int dir = open(path.fileSystemRepresentation, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (dir < 0 && (errno == EACCES || errno == EPERM) && wq_grant(path))
        dir = open(path.fileSystemRepresentation, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (dir < 0) {
        int err = errno;
        if (error) *error = @(strerror(err));
        errno = err;
        return nil;
    }
    struct stat opened;
    BOOL ok = fstat(dir, &opened) == 0 && [self isInsideShared:dir] &&
              (!expected || (opened.st_dev == expected->st_dev && opened.st_ino == expected->st_ino));
    NSArray<NSString *> *names = ok ? wq_list(path, error) : nil;
    int err = errno;
    // The listing went by path: the folder must still be the one opened.
    struct stat after;
    if (names && (lstat(path.fileSystemRepresentation, &after) != 0 ||
                  after.st_dev != opened.st_dev || after.st_ino != opened.st_ino || ![self isInsideShared:dir])) {
        names = nil;
        ok = NO;
    }
    close(dir);
    if (!ok) {
        // Not a refusal: a moved folder fails the request (or the ZIP) rather
        // than being skipped as unreadable.
        if (error) *error = WQLocalized(@"This folder changed while it was being read. Reload the page.");
        errno = EXDEV;
    } else if (!names) {
        errno = err;
    }
    return names;
}

#pragma mark Responses

- (void)respond:(int)fd status:(int)status type:(NSString *)type body:(NSData *)body head:(BOOL)head
          extra:(nullable NSDictionary<NSString *, NSString *> *)extra
{
    NSDictionary *reasons = @{@200: @"OK", @201: @"Created", @202: @"Accepted", @206: @"Partial Content", @411: @"Length Required", @507: @"Insufficient Storage", @409: @"Conflict", @302: @"Found", @400: @"Bad Request", @401: @"Unauthorized", @429: @"Too Many Requests", @503: @"Service Unavailable",
                              @403: @"Forbidden", @404: @"Not Found", @405: @"Method Not Allowed", @416: @"Range Not Satisfiable",
                              @431: @"Request Header Fields Too Large", @500: @"Internal Server Error"};
    NSMutableString *h = [NSMutableString stringWithFormat:@"HTTP/1.1 %d %@\r\nContent-Type: %@\r\nContent-Length: %lu\r\n"
                          "Connection: close\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\n"
                          "Referrer-Policy: no-referrer\r\nX-Frame-Options: DENY\r\n",
                          status, reasons[@(status)] ?: @"OK", type, (unsigned long)body.length];
    [extra enumerateKeysAndObjectsUsingBlock:^(NSString *k, NSString *v, BOOL * __unused stop) { [h appendFormat:@"%@: %@\r\n", k, v]; }];
    [h appendString:@"\r\n"];
    NSData *headData = [h dataUsingEncoding:NSUTF8StringEncoding];
    if (!WQWebSend(fd, headData.bytes, headData.length)) return;
    if (!head && body.length) WQWebSend(fd, body.bytes, body.length);
}

- (void)respondError:(int)fd status:(int)status message:(NSString *)message head:(BOOL)head
{
    NSString *page = [self pageShellWithTitle:_title body:[NSString stringWithFormat:@"<p class=\"empty\">%@</p>"
                                                           "<p><a class=\"pill\" href=\"/browse/\">%@</a></p>",
                                                           WQWebHTMLEscape(message), WQWebHTMLEscape(_title)]];
    [self respond:fd status:status type:@"text/html; charset=utf-8" body:[page dataUsingEncoding:NSUTF8StringEncoding] head:head
            extra:@{@"Content-Security-Policy": @"default-src 'none'; style-src 'unsafe-inline'"}];
}

static NSString *WQWebDisposition(NSString *kind, NSString *name)
{
    NSMutableString *ascii = [NSMutableString new];
    for (NSUInteger i = 0; i < name.length; i++) {
        unichar c = [name characterAtIndex:i];
        [ascii appendString:(c >= 0x20 && c < 0x7f && c != '"' && c != '\\') ? [NSString stringWithCharacters:&c length:1] : @"_"];
    }
    return [NSString stringWithFormat:@"%@; filename=\"%@\"; filename*=UTF-8''%@", kind, ascii, WQWebEncode(name)];
}

- (void)sendFile:(int)fd path:(NSString *)path expected:(const struct stat *)expected download:(BOOL)download
          range:(nullable NSString *)range head:(BOOL)head
{
    int file = wq_open_for_reading(path);
    struct stat st;
    // The file sent is the one resolved inside the shared folder.
    if (file < 0 || fstat(file, &st) != 0 || !S_ISREG(st.st_mode) || st.st_dev != expected->st_dev ||
        st.st_ino != expected->st_ino || ![self isInsideShared:file]) {
        if (file >= 0) close(file);
        [self respondError:fd status:403 message:WQLocalized(@"WQ Files can't open this file.") head:head];
        return;
    }
    unsigned long long size = (unsigned long long)st.st_size, start = 0, last = size ? size - 1 : 0;
    BOOL partial = NO;
    // One range, strictly parsed; anything malformed is ignored (the whole
    // file is sent), as HTTP allows.
    if (range && size > 0) {
        switch (WQWebParseRange(range, size, &start, &last)) {
            case WQWebRangeNone: start = 0; last = size - 1; break;
            case WQWebRangeUnsatisfiable:
                close(file);
                [self respond:fd status:416 type:@"text/plain" body:[NSData data] head:head
                        extra:@{@"Content-Range": [NSString stringWithFormat:@"bytes */%llu", size]}];
                return;
            case WQWebRangePartial: partial = YES; break;
        }
    }
    NSString *name = path.lastPathComponent;
    UTType *type = [UTType typeWithFilenameExtension:name.pathExtension];
    NSString *mime = type.preferredMIMEType ?: @"application/octet-stream";
    // Only types a browser shows without running anything open in the tab;
    // other text is shown as plain text, everything else downloads.
    BOOL media = [mime hasPrefix:@"image/"] || [mime hasPrefix:@"video/"] || [mime hasPrefix:@"audio/"] ||
                 [mime isEqualToString:@"application/pdf"];
    if ([mime isEqualToString:@"image/svg+xml"]) media = NO;
    BOOL text = !media && type && [type conformsToType:UTTypeText];
    BOOL inlineView = !download && (media || text);
    if (text) mime = @"text/plain; charset=utf-8";
    if (!inlineView && !text && !media) mime = @"application/octet-stream";
    unsigned long long length = size ? last - start + 1 : 0;
    NSMutableDictionary *extra = [@{@"Accept-Ranges": @"bytes",
                                    @"Content-Disposition": WQWebDisposition(inlineView ? @"inline" : @"attachment", name)} mutableCopy];
    if (![mime isEqualToString:@"application/pdf"]) extra[@"Content-Security-Policy"] = @"sandbox; default-src 'none'; img-src 'self'; media-src 'self'";
    if (partial) extra[@"Content-Range"] = [NSString stringWithFormat:@"bytes %llu-%llu/%llu", start, last, size];
    NSMutableString *h = [NSMutableString stringWithFormat:@"HTTP/1.1 %@\r\nContent-Type: %@\r\nContent-Length: %llu\r\n"
                          "Connection: close\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\n"
                          "Referrer-Policy: no-referrer\r\n", partial ? @"206 Partial Content" : @"200 OK", mime, length];
    [extra enumerateKeysAndObjectsUsingBlock:^(NSString *k, NSString *v, BOOL * __unused stop) { [h appendFormat:@"%@: %@\r\n", k, v]; }];
    [h appendString:@"\r\n"];
    NSData *headData = [h dataUsingEncoding:NSUTF8StringEncoding];
    if (!WQWebSend(fd, headData.bytes, headData.length) || head) { close(file); return; }
    char *buffer = malloc(kWQWebChunk);
    unsigned long long offset = start, remaining = length;
    while (remaining > 0 && !_stopped) {
        size_t want = (size_t)MIN((unsigned long long)kWQWebChunk, remaining);
        ssize_t n = pread(file, buffer, want, (off_t)offset);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0 || !WQWebSend(fd, buffer, (size_t)n)) break;
        offset += (unsigned long long)n;
        remaining -= (unsigned long long)n;
    }
    free(buffer);
    close(file);
}

- (void)sendZip:(int)fd path:(NSString *)path components:(NSArray<NSString *> *)components head:(BOOL)head
{
    // HEAD: the headers only, without a length. Building the whole archive
    // (in temporary storage) just to learn its size and drop it
    // is not worth it.
    if (head) {
        static const char reply[] = "HTTP/1.1 200 OK\r\nContent-Type: application/zip\r\nConnection: close\r\n"
                                    "Cache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\n\r\n";
        WQWebSend(fd, reply, sizeof reply - 1);
        return;
    }
    NSString *dir = [NSTemporaryDirectory() stringByAppendingPathComponent:[@"WQWeb-" stringByAppendingString:NSUUID.UUID.UUIDString]];
    [NSFileManager.defaultManager createDirectoryAtPath:dir withIntermediateDirectories:YES attributes:nil error:nil];
    NSString *name = components.count ? components.lastObject : (_title.length ? _title : path.lastPathComponent);
    NSString *zip = [dir stringByAppendingPathComponent:[[name stringByReplacingOccurrencesOfString:@"/" withString:@"_"] stringByAppendingPathExtension:@"zip"]];
    WQArchiveIO *io = [WQArchiveIO new];
    io.stat = ^BOOL(NSString *p, struct stat *s) { return wq_stat(p, s); };
    __weak typeof(self) weakIO = self;
    io.list = ^NSArray<NSString *> *(NSString *d) {
        WQWebServer *me = weakIO;
        NSArray<NSString *> *names = me ? [me listShared:d expected:NULL error:NULL] : nil;
        return [names filteredArrayUsingPredicate:[NSPredicate predicateWithBlock:
            ^BOOL(NSString *name, NSDictionary *__unused bindings) {
                return ![name.lowercaseString hasPrefix:kWQUploadStagePrefix];
            }]];
    };
    io.openRead = ^int(NSString *p) {
        int file = wq_open_for_reading(p);
        WQWebServer *me = weakIO;
        if (file >= 0 && (!me || ![me isInsideShared:file])) { close(file); errno = EXDEV; return -1; }
        return file;
    };
    io.skipUnreadable = YES;
    io.expectedUnreadableNames = [NSSet setWithObject:@".com.apple.mobile_container_manager.metadata.plist"];
    NSArray<NSString *> *paths = @[path];
    if (!components.count && _entries) paths = [_entries.allValues valueForKey:@"path"];
    NSString *error = nil;
    __weak typeof(self) weakSelf = self;
    // One archive at a time: each is built in temporary storage first, so a few requests at once could fill the device.
    static dispatch_semaphore_t oneZip;
    static dispatch_once_t once;
    dispatch_once(&once, ^{ oneZip = dispatch_semaphore_create(1); });
    // Waiting for its turn, a request gives up when its browser has gone or
    // after two minutes: it holds one of the few connections all the while.
    CFAbsoluteTime waitingSince = CFAbsoluteTimeGetCurrent();
    while (dispatch_semaphore_wait(oneZip, dispatch_time(DISPATCH_TIME_NOW, NSEC_PER_SEC / 2)) != 0) {
        BOOL waitedOut = CFAbsoluteTimeGetCurrent() - waitingSince > kWQWebZipWaitSeconds;
        if (_stopped || WQWebClientGone(fd) || waitedOut) {
            [NSFileManager.defaultManager removeItemAtPath:dir error:nil];
            if (waitedOut && !_stopped)
                [self respondError:fd status:503 message:WQLocalizedFormat(@"The ZIP could not be created: %@", @"busy") head:head];
            return;
        }
    }
    // The archive is built in full before the first byte is sent, so a
    // browser that left (a closed tab, a reload) went unnoticed until the
    // end. Looked at four times a second, not for every block written.
    __block CFAbsoluteTime lastLook = 0;
    __block BOOL gone = NO;
    NSUInteger special = 0;
    BOOL ok = wq_zip_write(paths, zip, io, ^BOOL {
        WQWebServer *me = weakSelf;
        if (!me || me->_stopped || gone) return YES;
        CFAbsoluteTime now = CFAbsoluteTimeGetCurrent();
        if (now - lastLook < 0.25) return NO;
        lastLook = now;
        gone = WQWebClientGone(fd);
        return gone;
    }, nil, &special, &error);
    if (!ok && gone) {
        wq_log(@"wifi sharing: the browser left while a ZIP was being built; stopped");
        [NSFileManager.defaultManager removeItemAtPath:dir error:nil];
        dispatch_semaphore_signal(oneZip);
        return;
    }
    // The next archive starts only once this one is sent and removed: two
    // finished archives never sit in temporary storage at once.
    if (!ok) {
        [NSFileManager.defaultManager removeItemAtPath:dir error:nil];
        dispatch_semaphore_signal(oneZip);
        [self respondError:fd status:500 message:WQLocalizedFormat(@"The ZIP could not be created: %@", error ?: @"?") head:head];
        return;
    }
    // Items were left out (unreadable, or links and special files a ZIP
    // can't hold): the download says so in its name rather than passing for
    // a complete copy, as Share's ZIP says so before it goes anywhere.
    NSUInteger omitted = io.unreadable + special;
    if (omitted) {
        NSString *marked = [dir stringByAppendingPathComponent:[WQLocalizedFormat(@"%@ (%lu items left out)",
                            zip.lastPathComponent.stringByDeletingPathExtension, (unsigned long)omitted)
                            stringByAppendingPathExtension:@"zip"]];
        if (rename(zip.fileSystemRepresentation, marked.fileSystemRepresentation) == 0) zip = marked;
        wq_log(@"wifi sharing: ZIP of %@ leaves out %lu unreadable items and %lu links or special files", name,
               (unsigned long)io.unreadable, (unsigned long)special);
    }
    int file = open(zip.fileSystemRepresentation, O_RDONLY);
    struct stat st;
    if (file >= 0 && fstat(file, &st) == 0) {
        NSString *h = [NSString stringWithFormat:@"HTTP/1.1 200 OK\r\nContent-Type: application/zip\r\nContent-Length: %lld\r\n"
                       "Content-Disposition: %@\r\nConnection: close\r\nCache-Control: no-store\r\n"
                       "X-Content-Type-Options: nosniff\r\n\r\n",
                       (long long)st.st_size, WQWebDisposition(@"attachment", zip.lastPathComponent)];
        NSData *headData = [h dataUsingEncoding:NSUTF8StringEncoding];
        if (WQWebSend(fd, headData.bytes, headData.length) && !head) {
            char *buffer = malloc(kWQWebChunk);
            ssize_t n;
            while (!_stopped && (n = read(file, buffer, kWQWebChunk)) > 0) if (!WQWebSend(fd, buffer, (size_t)n)) break;
            free(buffer);
        }
    }
    if (file >= 0) close(file);
    [NSFileManager.defaultManager removeItemAtPath:dir error:nil];
    dispatch_semaphore_signal(oneZip);
}

#pragma mark Page

- (NSArray<WQWebItem *> *)itemsIn:(NSString *)path components:(NSArray<NSString *> *)components error:(NSString **)error
{
    NSMutableArray<WQWebItem *> *items = [NSMutableArray new];
    NSArray<NSString *> *names;
    if (!components.count && _entries) names = _entries.allKeys;
    else {
        struct stat expected;
        names = [self resolve:components stat:&expected] ? [self listShared:path expected:&expected error:error] : nil;
        if (!names && error && !*error) *error = WQLocalized(@"Not found.");
    }
    if (!names) return nil;
    BOOL containers = [@[@"Application", @"AppGroup", @"PluginKitPlugin", @"InternalDaemon", @"System"]
                       containsObject:path.lastPathComponent];
    for (NSString *name in names) {
        if ([name.lowercaseString hasPrefix:kWQUploadStagePrefix]) continue;
        WQWebItem *item = [WQWebItem new];
        item.name = name;
        WQWebEntry *entry = (!components.count && _entries) ? _entries[name] : nil;
        item.path = entry ? entry.path : [path stringByAppendingPathComponent:name];
        item.label = entry.label;
        if (entry) (void)wq_grant(item.path);
        struct stat st;
        if (!wq_stat(item.path, &st)) continue;
        item.isLink = S_ISLNK(st.st_mode);
        item.isDir = S_ISDIR(st.st_mode);
        item.readable = !item.isLink && wq_stat_readable(&st);
        item.size = (unsigned long long)st.st_size;
        item.modified = wq_date_for_timespec(st.st_mtimespec);
        if (!item.label && containers && item.isDir && WQWebLooksLikeUUID(name)) {
            NSString *bid = wq_container_label(item.path);
            item.label = bid ? (wq_display_name(bid) ?: bid) : nil;
        }
        [items addObject:item];
    }
    [items sortUsingComparator:^NSComparisonResult(WQWebItem *a, WQWebItem *b) {
        if (a.isDir != b.isDir) return a.isDir ? NSOrderedAscending : NSOrderedDescending;
        return [(a.label ?: a.name) localizedStandardCompare:(b.label ?: b.name)];
    }];
    return items;
}

// Upload: Upload Files button and drag and drop, one PUT per file with a
// progress bar; texts come from data- attributes so they are translated.
static NSString *const kWQWebScript =
    @"(function(){var b=document.body,base=b.dataset.upload;if(!base)return;"
    "var input=document.getElementById('wq-up'),box=document.getElementById('wq-box'),"
    "label=document.getElementById('wq-label'),bar=document.getElementById('wq-bar');"
    "function fmt(t,v){return t.replace('%@',v);}"
    "function lost(){label.textContent=b.dataset.lost;}"
    "function head(x,f){x.setRequestHeader('X-WQ-Upload','1');if(b.dataset.replace)x.setRequestHeader('X-WQ-Replace','1');}"
    "function failed(x){label.textContent=fmt(b.dataset.failed,x.responseText||x.status);}"
    "function send(files,i){if(i>=files.length){label.textContent=b.dataset.done;setTimeout(function(){location.reload();},700);return;}"
    "var f=files[i],url=base+encodeURIComponent(f.name),c=new XMLHttpRequest();box.hidden=false;bar.value=0;"
    "label.textContent=fmt(b.dataset.uploading,f.name)+(files.length>1?' ('+(i+1)+'/'+files.length+')':'');"
    "c.open('GET',url);head(c,f);c.setRequestHeader('X-WQ-Size',String(f.size));"
    "c.onload=function(){if(c.status>=200&&c.status<300)put(files,i,f,url);else failed(c);};c.onerror=lost;c.send();}"
    "function put(files,i,f,url){var x=new XMLHttpRequest();x.open('PUT',url);head(x,f);"
    "x.upload.onprogress=function(e){if(e.lengthComputable)bar.value=e.loaded/e.total;};"
    "x.onload=function(){if(x.status>=200&&x.status<300)send(files,i+1);else failed(x);};"
    "x.onerror=lost;x.send(f);}"
    "input.addEventListener('change',function(){if(input.files.length)send(Array.prototype.slice.call(input.files),0);});"
    "document.addEventListener('dragover',function(e){e.preventDefault();b.classList.add('drag');});"
    "document.addEventListener('dragleave',function(e){if(!e.relatedTarget)b.classList.remove('drag');});"
    "document.addEventListener('drop',function(e){e.preventDefault();b.classList.remove('drag');"
    "var fs=Array.prototype.slice.call(e.dataTransfer.files||[]);if(fs.length)send(fs,0);});})();";

static NSString *const kWQWebUploadIcon =
    @"<svg viewBox=\"0 0 24 24\" aria-hidden=\"true\"><path fill=\"currentColor\" d=\"M12 21a1 1 0 0 1-1-1v-9.6l-3.3 3.3a1 1 0 1 1-1.4-1.4l5-5a1 1 0 0 1 1.4 0l5 5a1 1 0 1 1-1.4 1.4L13 10.4V20a1 1 0 0 1-1 1zM5 5a1 1 0 0 1 1-1h12a1 1 0 1 1 0 2H6a1 1 0 0 1-1-1z\"/></svg>";

static NSString *const kWQWebFolderIcon =
    @"<svg viewBox=\"0 0 24 24\" aria-hidden=\"true\"><path fill=\"currentColor\" d=\"M3 6.5A2.5 2.5 0 0 1 5.5 4h3.6c.6 0 1.2.25 1.6.7L12 6h6.5A2.5 2.5 0 0 1 21 8.5v9a2.5 2.5 0 0 1-2.5 2.5h-13A2.5 2.5 0 0 1 3 17.5z\"/></svg>";
static NSString *const kWQWebFileIcon =
    @"<svg viewBox=\"0 0 24 24\" aria-hidden=\"true\"><path fill=\"currentColor\" d=\"M6.5 2h7.2c.5 0 1 .2 1.4.6l4.3 4.3c.4.4.6.9.6 1.4V19.5A2.5 2.5 0 0 1 17.5 22h-11A2.5 2.5 0 0 1 4 19.5v-15A2.5 2.5 0 0 1 6.5 2zM13 3.8V8c0 .55.45 1 1 1h4.2z\"/></svg>";
static NSString *const kWQWebLinkIcon =
    @"<svg viewBox=\"0 0 24 24\" aria-hidden=\"true\"><path fill=\"currentColor\" d=\"M10.6 13.4a1 1 0 0 1 0-1.4l3.5-3.5a3 3 0 1 1 4.2 4.2l-2 2a1 1 0 1 1-1.4-1.4l2-2a1 1 0 1 0-1.4-1.4l-3.5 3.5a1 1 0 0 1-1.4 0zm2.8-2.8a1 1 0 0 1 0 1.4l-3.5 3.5a3 3 0 1 1-4.2-4.2l2-2a1 1 0 0 1 1.4 1.4l-2 2a1 1 0 1 0 1.4 1.4l3.5-3.5a1 1 0 0 1 1.4 0z\"/></svg>";
static NSString *const kWQWebDownloadIcon =
    @"<svg viewBox=\"0 0 24 24\" aria-hidden=\"true\"><path fill=\"currentColor\" d=\"M12 3a1 1 0 0 1 1 1v9.6l3.3-3.3a1 1 0 1 1 1.4 1.4l-5 5a1 1 0 0 1-1.4 0l-5-5a1 1 0 1 1 1.4-1.4l3.3 3.3V4a1 1 0 0 1 1-1zM5 19a1 1 0 0 1 1-1h12a1 1 0 1 1 0 2H6a1 1 0 0 1-1-1z\"/></svg>";

// Tile tone for a file (WQ Prism uses colored tiles like the app's cards).
static NSString *WQWebTone(WQWebItem *item)
{
    if (item.isDir) return @"sky";
    UTType *type = [UTType typeWithFilenameExtension:item.name.pathExtension];
    if (!type) return @"gray";
    if ([type conformsToType:UTTypeImage]) return @"pink";
    if ([type conformsToType:UTTypeMovie] || [type conformsToType:UTTypeVideo]) return @"violet";
    if ([type conformsToType:UTTypeAudio]) return @"orange";
    if ([type conformsToType:UTTypeArchive]) return @"amber";
    if ([type conformsToType:UTTypeDatabase] || [item.name.pathExtension.lowercaseString isEqualToString:@"sqlite"]) return @"mint";
    if ([type conformsToType:UTTypeText] || [type conformsToType:UTTypePropertyList]) return @"indigo";
    return @"gray";
}

- (NSString *)styleSheet
{
    BOOL prism = wq_prism_enabled();
    NSMutableString *css = [NSMutableString stringWithString:
        @":root{color-scheme:light dark}"
        "*{box-sizing:border-box}"
        "body{margin:0;min-height:100vh;font:16px/1.4 -apple-system,BlinkMacSystemFont,\"SF Pro Text\",\"Segoe UI\",Roboto,\"Helvetica Neue\",Arial,sans-serif;"
        "-webkit-font-smoothing:antialiased;color:var(--text);background:var(--bg)}"
        "a{color:inherit;text-decoration:none}"
        ".wrap{max-width:920px;margin:0 auto;padding:28px 16px 56px}"
        ".top{display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap}"
        ".brand{font-size:13px;font-weight:600;letter-spacing:.02em;color:var(--sub)}"
        "h1{font-size:34px;line-height:1.15;font-weight:700;letter-spacing:-.02em;margin:10px 0 6px;overflow-wrap:anywhere}"
        ".path{direction:ltr;unicode-bidi:isolate;font:12.5px/1.45 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;color:var(--sub);overflow-wrap:anywhere}"
        ".path a{color:var(--accent)}"
        ".bar{display:flex;gap:10px;flex-wrap:wrap;margin:16px 0 18px}"
        ".pill{display:inline-flex;align-items:center;gap:7px;padding:9px 15px;border-radius:999px;font-size:15px;font-weight:600;"
        "color:var(--accent);background:var(--pill)}"
        ".pill svg{width:17px;height:17px}"
        ".list{overflow:hidden;border-radius:var(--radius);background:var(--card);border:1px solid var(--stroke)}"
        ".row{display:flex;align-items:center;gap:14px;padding:11px 14px 11px 16px;position:relative}"
        ".row+.row:before{content:\"\";position:absolute;top:0;inset-inline-start:66px;inset-inline-end:0;border-top:1px solid var(--sep)}"
        "a.main{display:flex;align-items:center;gap:14px;flex:1;min-width:0}"
        ".icon{width:36px;height:36px;flex:none;display:flex;align-items:center;justify-content:center}"
        ".icon svg{width:22px;height:22px}"
        ".text{min-width:0;flex:1}"
        ".name{font-weight:500;overflow-wrap:anywhere}"
        ".meta{font-size:13px;color:var(--sub);margin-top:1px;overflow-wrap:anywhere}"
        ".act{flex:none;width:34px;height:34px;border-radius:999px;display:flex;align-items:center;justify-content:center;color:var(--accent);background:var(--pill)}"
        ".act svg{width:18px;height:18px}"
        ".chev{flex:none;color:var(--sub);font-size:20px;opacity:.6}"
        ".off{opacity:.45}"
        ".empty{padding:22px 18px;color:var(--sub);text-align:center}"
        ".foot{margin-top:18px;font-size:12.5px;color:var(--sub);text-align:center}"
        "@media (hover:hover){a.main:hover .name{text-decoration:underline}.act:hover,.pill:hover{filter:brightness(1.1)}}"
        "label.pill{cursor:pointer}#wq-up{position:absolute;width:1px;height:1px;opacity:0}"
        ".upbox{margin:0 0 16px;padding:12px 16px;border-radius:var(--radius);background:var(--card);border:1px solid var(--stroke)}"
        ".upbox[hidden]{display:none}.upbox progress{width:100%;height:6px;margin-top:8px;accent-color:var(--accent)}"
        ".hint{font-size:13px;color:var(--sub);margin:-6px 0 14px}"
        "body.drag .list{outline:2px dashed var(--accent);outline-offset:4px}"];
    if (!prism) {
        // Classic design: iOS grouped list.
        [css appendString:
            @":root{--bg:#f2f2f7;--text:#000;--sub:rgba(60,60,67,.6);--card:#fff;--stroke:transparent;--sep:rgba(60,60,67,.18);"
            "--accent:#007aff;--pill:rgba(0,122,255,.1);--radius:12px}"
            "@media (prefers-color-scheme:dark){:root{--bg:#000;--text:#fff;--sub:rgba(235,235,245,.6);--card:#1c1c1e;"
            "--sep:rgba(84,84,88,.6);--accent:#0a84ff;--pill:rgba(10,132,255,.18)}}"
            ".icon{color:var(--accent)}.icon.file{color:var(--sub)}"];
        return css;
    }
    // WQ Prism: the app's backdrop (same palette, so Plain Background and the
    // picked Background Color apply), translucent cards and colored tiles.
    NSString *(^backdrop)(BOOL) = ^NSString *(BOOL dark) {
        WQPrismPalette *p = wq_prism_palette(dark);
        NSArray *spots = @[@"12% 12%", @"86% 6%", @"74% 78%", @"4% 96%"];
        NSMutableArray *layers = [NSMutableArray new];
        for (NSUInteger i = 0; i < p.glows.count && i < spots.count; i++)
            [layers addObject:[NSString stringWithFormat:@"radial-gradient(circle at %@, %@ 0, transparent 38vmax)", spots[i], WQWebCSSColor(p.glows[i])]];
        [layers addObject:[NSString stringWithFormat:@"linear-gradient(%@, %@)", WQWebCSSColor(p.baseTop), WQWebCSSColor(p.baseBottom)]];
        return [NSString stringWithFormat:@"%@;background-attachment:fixed", [layers componentsJoinedByString:@","]];
    };
    [css appendFormat:
        @":root{--text:#0b1020;--sub:rgba(20,28,52,.6);--card:rgba(255,255,255,.72);--stroke:rgba(255,255,255,.7);--sep:rgba(20,28,52,.1);"
        "--accent:#3f63f0;--pill:rgba(94,128,255,.14);--radius:22px}"
        "body{background:%@}"
        "@media (prefers-color-scheme:dark){:root{--text:#f4f6ff;--sub:rgba(226,232,255,.62);--card:rgba(28,30,40,.66);"
        "--stroke:rgba(255,255,255,.08);--sep:rgba(255,255,255,.08);--accent:#8aa2ff;--pill:rgba(94,128,255,.2)}body{background:%@}}"
        "%@"
        ".list{backdrop-filter:blur(22px) saturate(1.4);-webkit-backdrop-filter:blur(22px) saturate(1.4);box-shadow:0 10px 30px rgba(0,0,0,.12)}"
        ".icon{border-radius:10px;color:#fff;box-shadow:inset 0 0 0 .5px rgba(255,255,255,.25)}"
        ".row+.row:before{left:66px}"
        ".sky{background:linear-gradient(135deg,#8ad9ff,#3d7dff)}.pink{background:linear-gradient(135deg,#ff9ec7,#f0457f)}"
        ".violet{background:linear-gradient(135deg,#b59bff,#7a4dff)}.orange{background:linear-gradient(135deg,#ffbb73,#ff7a2e)}"
        ".amber{background:linear-gradient(135deg,#ffd970,#f2a400)}.mint{background:linear-gradient(135deg,#62ebc8,#12b39a)}"
        ".indigo{background:linear-gradient(135deg,#9ea3ff,#5658e8)}.gray{background:linear-gradient(135deg,#b7bfd0,#7b8498)}"
        "h1{font-size:36px}",
        backdrop(NO), backdrop(YES), [self themeAccentCSS]];
    return css;
}

// An imported theme's accent replaces the page's default blue.
- (NSString *)themeAccentCSS
{
    WQTheme *theme = wq_active_theme();
    UIColor *light = [theme appearanceDark:NO].accent, *dark = [theme appearanceDark:YES].accent;
    NSMutableString *css = [NSMutableString new];
    if (light) [css appendFormat:@":root{--accent:%@;--pill:%@}", WQWebCSSColor(light), WQWebCSSColor([light colorWithAlphaComponent:0.14])];
    if (dark) [css appendFormat:@"@media (prefers-color-scheme:dark){:root{--accent:%@;--pill:%@}}", WQWebCSSColor(dark), WQWebCSSColor([dark colorWithAlphaComponent:0.2])];
    return css;
}

- (NSString *)pageShellWithTitle:(NSString *)title body:(NSString *)body
{
    return [self pageShellWithTitle:title body:body upload:nil];
}

- (NSString *)pageShellWithTitle:(NSString *)title body:(NSString *)body upload:(nullable NSString *)uploadBase
{
    NSString *attributes = @"", *script = @"";
    if (uploadBase) {
        attributes = [NSString stringWithFormat:@" data-upload=\"%@\" data-uploading=\"%@\" data-done=\"%@\" data-failed=\"%@\" data-lost=\"%@\"",
                      WQWebHTMLEscape(uploadBase), WQWebHTMLEscape(WQLocalized(@"Uploading %@…")),
                      WQWebHTMLEscape(WQLocalized(@"Uploaded.")), WQWebHTMLEscape(WQLocalized(@"Upload failed: %@")),
                      WQWebHTMLEscape(WQLocalized(@"Upload failed: the connection was lost. Keep WQ Files open and on screen until the upload finishes."))];
        if (self.replaceExisting) attributes = [attributes stringByAppendingString:@" data-replace=\"1\""];
        script = @"<script src=\"/app.js\"></script>";
    }
    NSString *language = WQLanguageInUse();
    NSString *direction = [NSLocale characterDirectionForLanguage:language] == NSLocaleLanguageDirectionRightToLeft
        ? @"rtl" : @"ltr";
    return [NSString stringWithFormat:
        @"<!doctype html><html lang=\"%@\" dir=\"%@\"><head><meta charset=\"utf-8\">"
        "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><meta name=\"robots\" content=\"noindex\">"
        "<title>%@ · WQ Files</title><style>%@</style></head><body%@><div class=\"wrap\">"
        "<div class=\"top\"><div class=\"brand\">WQ FILES · %@</div></div>%@</div>%@</body></html>",
        WQWebHTMLEscape(language), direction, WQWebHTMLEscape(title), [self styleSheet], attributes,
        WQWebHTMLEscape(WQLocalized(self.allowUploads ? @"Uploads on" : @"Read-only").uppercaseString), body, script];
}

- (NSString *)pageFor:(NSString *)path components:(NSArray<NSString *> *)components
{
    NSString *error = nil;
    NSArray<WQWebItem *> *items = [self itemsIn:path components:components error:&error];
    BOOL prism = wq_prism_enabled();
    NSString *title = components.count ? components.lastObject : _title;
    if (components.count == 1 && _entries[components[0]].label) title = _entries[components[0]].label;
    NSMutableString *body = [NSMutableString new];
    [body appendFormat:@"<h1>%@</h1>", WQWebHTMLEscape(title)];
    // Breadcrumbs: the shared folder, then each component.
    NSMutableString *crumbs = [NSMutableString stringWithFormat:@"<a href=\"/browse/\">%@</a>", WQWebHTMLEscape(_root)];
    for (NSUInteger i = 0; i < components.count; i++) {
        NSString *href = [NSString stringWithFormat:@"/browse/%@/", WQWebEncodePath([components subarrayWithRange:NSMakeRange(0, i + 1)])];
        [crumbs appendFormat:@"/<a href=\"%@\">%@</a>", href, WQWebHTMLEscape(components[i])];
    }
    [body appendFormat:@"<div class=\"path\">%@</div><div class=\"bar\">", crumbs];
    if (components.count) {
        NSString *up = [NSString stringWithFormat:@"/browse/%@%@", WQWebEncodePath([components subarrayWithRange:NSMakeRange(0, components.count - 1)]),
                        components.count > 1 ? @"/" : @""];
        [body appendFormat:@"<a class=\"pill\" href=\"%@\">‹ %@</a>", up, WQWebHTMLEscape(WQLocalized(@"Up"))];
    }
    [body appendFormat:@"<a class=\"pill\" href=\"/zip/%@\">%@ %@</a>", WQWebEncodePath(components), kWQWebDownloadIcon,
                       WQWebHTMLEscape(WQLocalized(@"Download Folder as ZIP"))];
    // Uploads go into real folders, not into a container root (App Data…).
    NSString *uploadBase = nil;
    if (self.allowUploads && items && !(!components.count && _entries)) {
        uploadBase = [NSString stringWithFormat:@"/upload/%@%@", WQWebEncodePath(components), components.count ? @"/" : @""];
        [body appendFormat:@"<label class=\"pill\" for=\"wq-up\">%@ %@</label><input id=\"wq-up\" type=\"file\" multiple>",
                           kWQWebUploadIcon, WQWebHTMLEscape(WQLocalized(@"Upload Files…"))];
    }
    [body appendString:@"</div>"];
    if (uploadBase) {
        [body appendFormat:@"<div class=\"hint\">%@</div><div class=\"upbox\" id=\"wq-box\" hidden><div id=\"wq-label\"></div>"
                           "<progress id=\"wq-bar\" max=\"1\" value=\"0\"></progress></div>",
                           WQWebHTMLEscape(WQLocalized(self.replaceExisting ? @"Drop files here or use Upload Files. A file with the same name is replaced; the old one is kept in File Backups on the device."
                                                                            : @"Drop files here or use Upload Files. Nothing is overwritten."))];
    }
    [body appendString:@"<div class=\"list\">"];
    if (!items) {
        [body appendFormat:@"<div class=\"empty\">%@</div>", WQWebHTMLEscape(WQLocalized(@"WQ Files can't open this folder."))];
    } else if (!items.count) {
        [body appendFormat:@"<div class=\"empty\">%@</div>", WQWebHTMLEscape(WQLocalized(@"This folder is empty."))];
    }
    NSDateFormatter *dates = [NSDateFormatter new];
    dates.dateStyle = NSDateFormatterMediumStyle;
    dates.timeStyle = NSDateFormatterShortStyle;
    for (WQWebItem *item in items) {
        NSString *rel = WQWebEncodePath([components arrayByAddingObject:item.name]);
        NSString *shown = item.label ?: item.name;
        NSMutableArray *meta = [NSMutableArray new];
        if (item.label) [meta addObject:WQWebHTMLEscape(item.name)];
        if (!item.isDir && !item.isLink) [meta addObject:WQWebHTMLEscape(wq_size_text(item.size))];
        if (item.modified) [meta addObject:WQWebHTMLEscape([dates stringFromDate:item.modified])];
        if (item.isLink) [meta addObject:WQWebHTMLEscape(WQLocalized(@"Symbolic link"))];
        else if (!item.readable) [meta addObject:WQWebHTMLEscape(WQLocalized(@"No access"))];
        NSString *icon = item.isLink ? kWQWebLinkIcon : item.isDir ? kWQWebFolderIcon : kWQWebFileIcon;
        NSString *tone = prism ? (item.isLink ? @"gray" : WQWebTone(item)) : (item.isDir ? @"" : @"file");
        NSString *inner = [NSString stringWithFormat:@"<span class=\"icon %@\">%@</span><span class=\"text\"><div class=\"name\">%@</div>"
                           "<div class=\"meta\">%@</div></span>", tone, icon, WQWebHTMLEscape(shown), [meta componentsJoinedByString:@" · "]];
        if (item.isLink || !item.readable) {
            [body appendFormat:@"<div class=\"row off\"><span class=\"main\" style=\"display:flex;align-items:center;gap:14px;flex:1;min-width:0\">%@</span></div>", inner];
        } else if (item.isDir) {
            [body appendFormat:@"<div class=\"row\"><a class=\"main\" href=\"/browse/%@/\">%@</a>"
                               "<a class=\"act\" href=\"/zip/%@\" title=\"%@\" aria-label=\"%@\">%@</a><span class=\"chev\">›</span></div>",
                               rel, inner, rel, WQWebHTMLEscape(WQLocalized(@"Download Folder as ZIP")),
                               WQWebHTMLEscape(WQLocalized(@"Download Folder as ZIP")), kWQWebDownloadIcon];
        } else {
            [body appendFormat:@"<div class=\"row\"><a class=\"main\" href=\"/file/%@\" target=\"_blank\" rel=\"noopener\">%@</a>"
                               "<a class=\"act\" href=\"/file/%@?dl=1\" title=\"%@\" aria-label=\"%@\">%@</a><span class=\"chev\" style=\"visibility:hidden\">›</span></div>",
                               rel, inner, rel, WQWebHTMLEscape(WQLocalized(@"Download")), WQWebHTMLEscape(WQLocalized(@"Download")), kWQWebDownloadIcon];
        }
    }
    [body appendString:@"</div>"];
    [body appendFormat:@"<div class=\"foot\">%@</div>", WQWebHTMLEscape(items ? (self.allowUploads ? WQLocalizedFormat(@"%lu items", (unsigned long)items.count)
                                                                                           : WQLocalizedFormat(@"%lu items · read-only", (unsigned long)items.count))
                                                                         : WQLocalized(@"Read-only"))];
    return [self pageShellWithTitle:title body:body upload:uploadBase];
}

@end

#pragma mark - Sharing screen

@interface WQWebShareViewController : UITableViewController
@end

@implementation WQWebShareViewController {
    NSString *_root, *_folderTitle;
    NSArray<WQWebEntry *> *_entries;
    WQWebServer *_server;
    NSString *_problem;
    NSMutableArray<NSString *> *_requests;
    UIImage *_qr;
    // Allow Uploads starts off on every visit; Replace Existing Files is
    // remembered (it does nothing until uploads are allowed).
    BOOL _uploadable, _allowUploads, _replaceExisting, _allowMCPWrites;
    // Going to the background during an upload: the time iOS gives to finish
    // it before sharing stops, and the check for when it has.
    UIBackgroundTaskIdentifier _finishTask;
    NSTimer *_finishTimer;
}

- (instancetype)initWithRoot:(NSString *)root title:(NSString *)title entries:(NSArray<WQWebEntry *> *)entries uploadable:(BOOL)uploadable
{
    if ((self = [super initWithStyle:UITableViewStyleInsetGrouped])) {
        _uploadable = uploadable && !entries.count;   // container roots: only their containers' folders
        _root = [root copy];
        _folderTitle = [title copy];
        _entries = [entries copy];
        _requests = [NSMutableArray new];
        _finishTask = UIBackgroundTaskInvalid;
        _replaceExisting = [NSUserDefaults.standardUserDefaults boolForKey:kWQSharingReplacePref];
        self.title = WQLocalizedNullable(@"Wi-Fi Sharing");
    }
    return self;
}

- (void)viewDidLoad
{
    [super viewDidLoad];
    if (wq_prism_enabled()) {
        wq_prism_install_background(self);
        self.tableView.backgroundColor = UIColor.clearColor;
    }
    self.navigationItem.rightBarButtonItem = [[UIBarButtonItem alloc] initWithTitle:WQLocalizedNullable(@"Done")
        style:UIBarButtonItemStylePlain target:self action:@selector(close)];
    [NSNotificationCenter.defaultCenter addObserver:self selector:@selector(backgrounded)
                                               name:UIApplicationDidEnterBackgroundNotification object:nil];
    [NSNotificationCenter.defaultCenter addObserver:self selector:@selector(returned)
                                               name:UIApplicationWillEnterForegroundNotification object:nil];
    [self startSharing];
}

- (void)dealloc
{
    [NSNotificationCenter.defaultCenter removeObserver:self];
    [_finishTimer invalidate];
    if (_finishTask != UIBackgroundTaskInvalid) [UIApplication.sharedApplication endBackgroundTask:_finishTask];
    [_server stop];
    UIApplication.sharedApplication.idleTimerDisabled = NO;
}

- (void)close
{
    [self stopSharing];
    [self dismissViewControllerAnimated:YES completion:nil];
}

- (void)viewDidDisappear:(BOOL)animated
{
    [super viewDidDisappear:animated];
    if (self.navigationController.isBeingDismissed || self.isBeingDismissed || !self.view.window) [self stopSharing];
}

- (void)backgrounded
{
    if (!_server.running || _finishTask != UIBackgroundTaskInvalid) return;
    // An upload under way gets the time iOS allows to finish (about 30 s)
    // instead of being cut off at once; sharing stops when it is done.
    if (_server.activeUploads > 0) {
        __weak typeof(self) weakSelf = self;
        _finishTask = [UIApplication.sharedApplication beginBackgroundTaskWithName:@"WQ Wi-Fi upload" expirationHandler:^{
            [weakSelf stopForBackground];
        }];
        if (_finishTask != UIBackgroundTaskInvalid) {
            wq_log(@"wifi sharing: WQ Files went to the background during an upload; letting it finish");
            _finishTimer = [NSTimer scheduledTimerWithTimeInterval:0.5 repeats:YES block:^(NSTimer *timer) {
                typeof(self) me = weakSelf;
                if (!me) { [timer invalidate]; return; }
                if (me->_server.activeUploads == 0) [me stopForBackground];
            }];
            return;
        }
    }
    [self stopForBackground];
}

- (void)stopForBackground
{
    if (!_server.running) { [self endFinishTask]; return; }
    BOOL cut = _server.activeUploads > 0;
    if (cut) wq_log(@"wifi sharing: background time ran out with an upload still running");
    [self stopSharing];
    _problem = WQLocalized(cut ? @"Sharing stopped because WQ Files went to the background. An upload that was still running did not finish."
                               : @"Sharing stopped because WQ Files went to the background.");
    [self.tableView reloadData];
}

// Back before the upload finished: sharing simply goes on.
- (void)returned
{
    [self endFinishTask];
}

- (void)endFinishTask
{
    [_finishTimer invalidate];
    _finishTimer = nil;
    if (_finishTask == UIBackgroundTaskInvalid) return;
    UIBackgroundTaskIdentifier task = _finishTask;
    _finishTask = UIBackgroundTaskInvalid;
    [UIApplication.sharedApplication endBackgroundTask:task];
}

- (void)startSharing
{
    [_server stop];
    // A new server each time: a new password.
    _allowMCPWrites = NO;
    _server = [[WQWebServer alloc] initWithRoot:_root title:_folderTitle rootEntries:_entries];
    _server.allowUploads = _allowUploads;
    _server.replaceExisting = _replaceExisting;
    _server.allowMCPWrites = _allowMCPWrites;
    __weak typeof(self) weakSelf = self;
    _server.requestHandler = ^(NSString *line) {
        typeof(self) me = weakSelf;
        if (!me) return;
        [me->_requests insertObject:line atIndex:0];
        if (me->_requests.count > 8) [me->_requests removeLastObject];
        [me.tableView reloadSections:[NSIndexSet indexSetWithIndex:3] withRowAnimation:UITableViewRowAnimationNone];
    };
    NSString *error = nil;
    _problem = [_server start:&error] ? nil : (error ?: WQLocalized(@"Sharing could not start."));
    _qr = _server.running ? [self qrFor:_server.address] : nil;
    UIApplication.sharedApplication.idleTimerDisabled = _server.running;   // a sleeping iPhone stops serving
    [self.tableView reloadData];
}

- (void)stopSharing
{
    [self endFinishTask];
    _allowMCPWrites = NO;
    _server.allowMCPWrites = NO;
    [_server stop];
    _qr = nil;
    UIApplication.sharedApplication.idleTimerDisabled = NO;
    if (self.isViewLoaded) [self.tableView reloadData];
}

// The footer text follows the switches. Reloaded after the switch has
// finished moving, so its animation isn't cut short.
- (void)reloadSharingFooter
{
    __weak typeof(self) weakSelf = self;
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, NSEC_PER_SEC / 4), dispatch_get_main_queue(), ^{
        typeof(self) me = weakSelf;
        if (!me || !me.isViewLoaded || [me.tableView numberOfSections] < 3) return;
        [UIView performWithoutAnimation:^{
            [me.tableView reloadSections:[NSIndexSet indexSetWithIndex:2] withRowAnimation:UITableViewRowAnimationNone];
        }];
    });
}

- (UIImage *)qrFor:(NSString *)text
{
    CIFilter *filter = [CIFilter filterWithName:@"CIQRCodeGenerator"];
    [filter setValue:[text dataUsingEncoding:NSUTF8StringEncoding] forKey:@"inputMessage"];
    [filter setValue:@"M" forKey:@"inputCorrectionLevel"];
    CIImage *image = [filter.outputImage imageByApplyingTransform:CGAffineTransformMakeScale(12, 12)];
    if (!image) return nil;
    CGImageRef cg = [[CIContext contextWithOptions:nil] createCGImage:image fromRect:image.extent];
    if (!cg) return nil;
    UIImage *result = [UIImage imageWithCGImage:cg scale:3 orientation:UIImageOrientationUp];
    CGImageRelease(cg);
    return result;
}

- (void)copyText:(NSString *)text
{
    if (!text.length) return;
    UIPasteboard.generalPasteboard.string = text;
    UINotificationFeedbackGenerator *haptic = [UINotificationFeedbackGenerator new];
    [haptic notificationOccurred:UINotificationFeedbackTypeSuccess];
}

#pragma mark Table

- (NSInteger)numberOfSectionsInTableView:(UITableView *)tableView { return 4; }

- (NSInteger)tableView:(UITableView *)tableView numberOfRowsInSection:(NSInteger)section
{
    if (section == 0) return 1;
    if (section == 1) return _server.running ? 4 : 0;
    if (section == 2) return _server.running ? 2 + (_uploadable ? 2 : 0) + (_uploadable && _allowUploads ? 1 : 0) : 1;
    return _server.running ? (NSInteger)MAX(_requests.count, 1) : 0;
}

- (NSString *)tableView:(UITableView *)tableView titleForHeaderInSection:(NSInteger)section
{
    return section == 3 && _server.running ? WQLocalized(@"Requests") : nil;
}

- (NSString *)tableView:(UITableView *)tableView titleForFooterInSection:(NSInteger)section
{
    if (section != 2) return nil;
    NSString *text = [NSString stringWithFormat:@"%@ %@",
        WQLocalized(@"Open the address in a browser on a computer or phone on the same Wi-Fi and sign in with the user and password. Files can be opened and downloaded. Sharing stops when you close this screen or leave WQ Files."),
        WQLocalized(wq_sharing_password() ? @"The password is the one set in Settings → Sharing Password."
                                          : @"The password changes each time; set a fixed one in Settings → Sharing Password.")];
    text = [text stringByAppendingFormat:@"\n\n%@", WQLocalized(@"The connection is not encrypted: others on the same network can read the password and the files. Share only on a network you trust.")];
    text = [text stringByAppendingFormat:@"\n\n%@", WQVerbatim(@"MCP clients connect to the MCP Endpoint shown above with HTTP Basic authentication (user wq and the password above). Tools are restricted to the shared folder and are read-only until Allow MCP Changes is enabled.")];
    if (_uploadable) text = [text stringByAppendingFormat:@"\n\n%@", _allowUploads && _replaceExisting
        ? WQLocalized(@"Allow Uploads: the browser can add files to this folder and its subfolders. Replace Existing Files is on: an upload replaces the file with the same name, and the old file is kept in File Backups. Folders are never replaced, and nothing is deleted.")
        : WQLocalized(@"Allow Uploads: the browser can add files to this folder and its subfolders. Nothing is overwritten or deleted: a file whose name is taken is saved as “name 2”.")];
    return text;
}

- (UITableViewCell *)tableView:(UITableView *)tableView cellForRowAtIndexPath:(NSIndexPath *)indexPath
{
    UITableViewCell *cell = [[UITableViewCell alloc] initWithStyle:UITableViewCellStyleDefault reuseIdentifier:nil];
    UIListContentConfiguration *c;
    if (indexPath.section == 0) {
        cell.selectionStyle = UITableViewCellSelectionStyleNone;
        UIStackView *stack = [UIStackView new];
        stack.axis = UILayoutConstraintAxisVertical;
        stack.alignment = UIStackViewAlignmentCenter;
        stack.spacing = 10;
        stack.translatesAutoresizingMaskIntoConstraints = NO;
        UILabel *status = [UILabel new];
        status.font = [UIFont preferredFontForTextStyle:UIFontTextStyleSubheadline];
        status.numberOfLines = 0;
        status.textAlignment = NSTextAlignmentCenter;
        BOOL on = _server.running;
        status.text = on ? WQLocalizedFormat(@"Sharing “%@” on Wi-Fi", _folderTitle) : (_problem ?: WQLocalized(@"Not sharing"));
        status.textColor = on ? UIColor.systemGreenColor : UIColor.secondaryLabelColor;
        [stack addArrangedSubview:status];
        if (on) {
            UILabel *address = [UILabel new];
            address.font = [UIFont monospacedSystemFontOfSize:22 weight:UIFontWeightSemibold];
            address.adjustsFontSizeToFitWidth = YES;
            address.minimumScaleFactor = 0.6;
            address.text = [_server.address stringByReplacingOccurrencesOfString:@"http://" withString:@""];
            [stack addArrangedSubview:address];
            if (_qr) {
                UIImageView *qr = [[UIImageView alloc] initWithImage:_qr];
                qr.layer.magnificationFilter = kCAFilterNearest;
                qr.backgroundColor = UIColor.whiteColor;
                qr.layer.cornerRadius = 12;
                qr.clipsToBounds = YES;
                qr.contentMode = UIViewContentModeScaleAspectFit;
                [qr.widthAnchor constraintEqualToConstant:180].active = YES;
                [qr.heightAnchor constraintEqualToConstant:180].active = YES;
                [stack addArrangedSubview:qr];
            }
        }
        [cell.contentView addSubview:stack];
        UILayoutGuide *m = cell.contentView.layoutMarginsGuide;
        [NSLayoutConstraint activateConstraints:@[
            [stack.leadingAnchor constraintEqualToAnchor:m.leadingAnchor],
            [stack.trailingAnchor constraintEqualToAnchor:m.trailingAnchor],
            [stack.topAnchor constraintEqualToAnchor:cell.contentView.topAnchor constant:18],
            [stack.bottomAnchor constraintEqualToAnchor:cell.contentView.bottomAnchor constant:-18],
        ]];
        return cell;
    }
    if (indexPath.section == 1) {
        c = [UIListContentConfiguration valueCellConfiguration];
        NSArray *titles = @[@"Address", @"Address", @"User", @"Password"];
        NSArray *values = @[_server.address ?: @"", [(_server.address ?: @"") stringByAppendingString:@"mcp"], _server.user, _server.password];
        c.text = indexPath.row == 1 ? WQVerbatim(@"MCP Endpoint") : WQLocalized(titles[(NSUInteger)indexPath.row]);
        c.secondaryText = values[(NSUInteger)indexPath.row];
        c.secondaryTextProperties.font = [UIFont monospacedSystemFontOfSize:17 weight:indexPath.row == 3 ? UIFontWeightSemibold : UIFontWeightRegular];
        c.secondaryTextProperties.color = UIColor.labelColor;
        c.prefersSideBySideTextAndSecondaryText = YES;
        cell.contentConfiguration = c;
        cell.accessoryView = [[UIImageView alloc] initWithImage:[UIImage systemImageNamed:@"doc.on.doc"]];
        cell.accessoryView.tintColor = UIColor.tertiaryLabelColor;
        return cell;
    }
    if (indexPath.section == 2 && _server.running && _uploadable && indexPath.row == 1) {
        c = [UIListContentConfiguration cellConfiguration];
        c.text = WQLocalized(@"Allow Uploads");
        c.image = [UIImage systemImageNamed:@"square.and.arrow.up"];
        cell.contentConfiguration = c;
        UISwitch *toggle = [UISwitch new];
        toggle.on = _allowUploads;
        __weak typeof(self) weakSelf = self;
        [toggle addAction:[UIAction actionWithHandler:^(UIAction *action) {
            typeof(self) me = weakSelf;
            if (!me) return;
            me->_allowUploads = ((UISwitch *)action.sender).isOn;
            me->_server.replaceExisting = me->_replaceExisting;
            me->_server.allowUploads = me->_allowUploads;
            NSIndexPath *replaceRow = [NSIndexPath indexPathForRow:2 inSection:2];
            [me.tableView performBatchUpdates:^{
                if (me->_allowUploads) [me.tableView insertRowsAtIndexPaths:@[replaceRow] withRowAnimation:UITableViewRowAnimationFade];
                else [me.tableView deleteRowsAtIndexPaths:@[replaceRow] withRowAnimation:UITableViewRowAnimationFade];
            } completion:nil];
            [me reloadSharingFooter];
        }] forControlEvents:UIControlEventValueChanged];
        cell.accessoryView = toggle;
        cell.selectionStyle = UITableViewCellSelectionStyleNone;
        return cell;
    }
    if (indexPath.section == 2 && _server.running && _uploadable && _allowUploads && indexPath.row == 2) {
        c = [UIListContentConfiguration cellConfiguration];
        c.text = WQLocalized(@"Replace Existing Files");
        c.image = [UIImage systemImageNamed:@"arrow.triangle.2.circlepath.doc.on.clipboard"];
        cell.contentConfiguration = c;
        UISwitch *toggle = [UISwitch new];
        toggle.on = _replaceExisting;
        __weak typeof(self) weakSelf = self;
        [toggle addAction:[UIAction actionWithHandler:^(UIAction *action) {
            typeof(self) me = weakSelf;
            if (!me) return;
            me->_replaceExisting = ((UISwitch *)action.sender).isOn;
            [NSUserDefaults.standardUserDefaults setBool:me->_replaceExisting forKey:kWQSharingReplacePref];
            me->_server.replaceExisting = me->_replaceExisting;
            [me reloadSharingFooter];
        }] forControlEvents:UIControlEventValueChanged];
        cell.accessoryView = toggle;
        cell.selectionStyle = UITableViewCellSelectionStyleNone;
        return cell;
    }
    if (indexPath.section == 2 && _server.running && _uploadable &&
        indexPath.row == 2 + (_allowUploads ? 1 : 0)) {
        c = [UIListContentConfiguration cellConfiguration];
        c.text = WQVerbatim(@"Allow MCP Changes");
        c.image = [UIImage systemImageNamed:@"terminal"];
        cell.contentConfiguration = c;
        UISwitch *toggle = [UISwitch new];
        toggle.on = _allowMCPWrites;
        __weak typeof(self) weakSelf = self;
        [toggle addAction:[UIAction actionWithHandler:^(UIAction *action) {
            typeof(self) me = weakSelf;
            if (!me) return;
            me->_allowMCPWrites = ((UISwitch *)action.sender).isOn;
            me->_server.allowMCPWrites = me->_allowMCPWrites;
            [me reloadSharingFooter];
        }] forControlEvents:UIControlEventValueChanged];
        cell.accessoryView = toggle;
        cell.selectionStyle = UITableViewCellSelectionStyleNone;
        return cell;
    }
    if (indexPath.section == 2) {
        c = [UIListContentConfiguration cellConfiguration];
        BOOL stop = _server.running && indexPath.row == [self tableView:tableView numberOfRowsInSection:2] - 1;
        if (_server.running && indexPath.row == 0) {
            c.text = WQLocalized(@"Copy Address");
            c.image = [UIImage systemImageNamed:@"link"];
            c.textProperties.color = self.view.tintColor;
        } else {
            c.text = WQLocalized(stop ? @"Stop Sharing" : @"Start Sharing");
            c.image = [UIImage systemImageNamed:stop ? @"stop.circle" : @"wifi"];
            c.textProperties.color = stop ? UIColor.systemRedColor : self.view.tintColor;
        }
        c.imageProperties.tintColor = c.textProperties.color;
        cell.contentConfiguration = c;
        return cell;
    }
    c = [UIListContentConfiguration cellConfiguration];
    c.text = _requests.count ? _requests[(NSUInteger)indexPath.row] : WQLocalized(@"No requests yet.");
    c.textProperties.font = [UIFont monospacedSystemFontOfSize:12 weight:UIFontWeightRegular];
    c.textProperties.color = _requests.count ? UIColor.labelColor : UIColor.secondaryLabelColor;
    c.textProperties.numberOfLines = 2;
    cell.contentConfiguration = c;
    cell.selectionStyle = UITableViewCellSelectionStyleNone;
    return cell;
}

- (void)tableView:(UITableView *)tableView didSelectRowAtIndexPath:(NSIndexPath *)indexPath
{
    [tableView deselectRowAtIndexPath:indexPath animated:YES];
    if (indexPath.section == 1) {
        NSArray *values = @[_server.address ?: @"", [(_server.address ?: @"") stringByAppendingString:@"mcp"], _server.user, _server.password];
        [self copyText:values[(NSUInteger)indexPath.row]];
    } else if (indexPath.section == 2) {
        if (_server.running && indexPath.row == 0) [self copyText:_server.address];
        else if (_server.running && indexPath.row == [self tableView:tableView numberOfRowsInSection:2] - 1) {
            [self stopSharing]; _problem = nil; [tableView reloadData];
        }
        else if (_server.running) return;   // the upload and MCP permission switches
        else [self startSharing];
    }
}

@end

void wq_present_wifi_sharing(UIViewController *host, NSString *root, NSString *title, NSArray<WQWebEntry *> *rootEntries, BOOL uploadable)
{
    WQWebShareViewController *share = [[WQWebShareViewController alloc] initWithRoot:root title:title entries:rootEntries uploadable:uploadable];
    UINavigationController *nav = [[UINavigationController alloc] initWithRootViewController:share];
    [host presentViewController:nav animated:YES completion:nil];
}
