"""Program-independent schedules with verification in a finite receiver.

The address uses the fixed strobe exponent b and the ordinary tick only.
A Reader consumes a single raw bit per tick. DuoReader consumes an adjacent
pair with the western bit at bit zero. Both use the same packet receiver.
"""

from research.track_flag.duo.track_flag_duo import Small
from research.track_pair_read.single.track_pair_read_single import Reader as Marker


def log2(n):
    return max(0, n.bit_length()-1)


def order(e):
    return log2(log2(e) >> 4) >> 1


def clip(x, n):
    return x & ((1 << n)-1)


def ticket(e):
    """Return side, raw square, and bit index within its block."""
    d = order(e)
    k = 4+2*d
    return 1 << d, clip(e >> k, 3 << (2*d)), clip(e, k)


def query(e):
    n, square, _ = ticket(e)
    return clip(square, 3*n)


def packet(d, x, k):
    """Raw header and cell digits, with row and block delimiters."""
    n = 1 << d
    i = clip(k, d)
    z = x >> ((3*(k >> d)) << d)
    previous, following = clip(z, 3*n), clip(z >> (3*n), 3*n)
    h = previous & 7
    a = previous >> (3*(i+1)) & 7
    b = following >> (3*i) & 7
    return (h | (a << 3) | (b << 6) | ((i == 0) << 9) |
            ((k == 0) << 10) | ((k+1 == 1 << (2*d)) << 11))


def signal(e):
    n, square, i = ticket(e)
    return packet(log2(n), square, i >> 4) >> (15-(i & 15)) & 1


def enabled(b, e):
    return log2(e) >= 2*b+16


def span(e, solo=True):
    return 6*(e+1)+2 if solo else 4*(e+1)


def ray_at(b, e, j, solo=True):
    """x(t)-t for j=t-T in epoch e. This form can avoid constructing T."""
    m = span(e, solo)
    jump = 12 if solo else 8
    live = enabled(b, e)
    opening = int(live and j >= -3)
    travel = max(0, j-m-int(solo))
    if live and travel >= (5 if solo else 2) and not signal(e):
        travel -= 1
    return -2-2*m-min(jump, opening+travel)


def address(b, tick, solo=True):
    """Absolute site from the strobe exponent and clock alone."""
    if b < 0 or tick < 0:
        raise ValueError("negative clock argument")
    e = max(0, (log2(tick >> b) >> 4)-1)
    t = 3 << (16*(e+1))
    if enabled(b, e):
        t -= query(e)+1
    return tick+ray_at(b, e, tick-(t << b), solo)


class Buffer:
    """Compact packet verifier. Only the fixed rule table is read-only."""

    def __init__(self, program):
        self.rules = program.rules
        self.limit = max(map(len, self.rules))
        self.index = self.value = 0
        self._reset()

    def _reset(self):
        self.phase = self.source = 0
        self.offset = self.limit
        self.ok = True

    def _done(self):
        return self.ok and self.offset >= len(self.rules[self.source])

    def push(self, bit):
        if bit not in (0, 1):
            raise ValueError("expected one bit")
        z = 2*self.value+bit
        if self.index < 15:
            self.index += 1
            self.value = z & 65535
            return False
        self.index = self.value = 0
        if z & 1024:
            self._reset()
        if z & 512:
            self.ok = self._done()
            self.source = self.phase
            self.offset = 0 if z & 7 == 6 else self.limit
            if z & 7:
                self.phase = (self.phase+1) % len(self.rules)
        expected = z >> 3 & 7
        if not expected:
            rule = self.rules[self.source]
            if self.offset < len(rule):
                expected = 4+2*int(rule[self.offset])
            self.offset = min(self.limit, self.offset+1)
        self.ok &= expected == z >> 6 & 7
        return z >> 11 == 1 and self._done()


class Reader:
    """One raw cell per tick. The packet bit arrives three ticks after a hit."""

    def __init__(self, program):
        self.front = Marker()
        self.delay = 0
        self.buffer = Buffer(program)

    def read(self, bit):
        pending = self.delay & 4
        self.delay = (2*self.delay+int(self.front.read(bit))) & 7
        return self.buffer.push(bit) if pending else False


class DuoReader:
    """Two adjacent cells per tick. The western bit follows the terminator."""

    def __init__(self, program):
        self.front = Small()
        self.delay = False
        self.buffer = Buffer(program)

    def read(self, pair):
        pending = self.delay
        self.delay = self.front.read(pair)
        return self.buffer.push(pair & 1) if pending else False
