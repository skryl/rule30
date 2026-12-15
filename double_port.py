"""The 28 right-moving rays used by the signed counter controller."""
from functools import lru_cache

BASE = 0x64e5
# B and C both even. See Rule30/DoublePortCore.lean.
_EVEN = (
    0x804e37c, 0x804ed71, 0x804e3e8, 0x804ed85,
    0x804e345, 0x804ed51, 0x804e3d1, 0x804eda8,
    0x804e378, 0x804ed75, 0x804e3ed, 0x804ed81,
    0x804e340, 0x804ed54, 0x804e3d5, 0x804edac,
)


def sweep(x, t):
    """Advance a little-endian strip with zero right exterior."""
    if x < 0 or t < 0:
        raise ValueError("expected a finite strip and a nonnegative duration")
    for _ in range(t):
        x ^= (x >> 1) | (x >> 2)
    return x


def _check(a, mask):
    if not 0 <= a < 16 or not 0 <= mask < 65536:
        raise ValueError("expected a four-bit phase and a 16-bit mask")


def debit(a, b, mask=BASE):
    """The amount to subtract from C at this launch."""
    _check(a, mask)
    return (b ^ (mask >> a)) & 1


def _calibration(a, mask):
    _check(a, mask)
    diff = BASE ^ mask
    twist = diff.bit_count() & 1
    # XOR differences at phases 1 through a. The bias at zero is zero.
    prefix = (diff & ((2 << a) - 2)).bit_count() & 1
    return prefix ^ (twist & a), twist


def _port(a, p, q):
    return _EVEN[a] ^ (p * (3 ^ ((0x22dd >> a) & 1))) ^ q


def code(a, b, c, mask=BASE):
    """Encode A and both current parities in the 28-bit launch word."""
    bias, twist = _calibration(a, mask)
    return _port(a, b & 1, (c & 1) ^ bias ^ (twist & b))


def read_a(x):
    """Decode A from the raw launch word alone."""
    low = (x >> 10) & 1
    second = (x >> 7) & 1
    third = ((x >> 5) ^ (x >> 6)) & 1
    high = 1 ^ ((x >> 2) & 1) ^ low ^ second ^ (low & second & third)
    return low + 2*second + 4*third + 8*high


@lru_cache(maxsize=128)
def _offset(a, bias, twist, paired=False):
    # Test both B parities with C even. Flipping C complements ray 0.
    x = _port(a, 0, bias)
    y = _port(a, 1, bias ^ twist)
    for d in range(27 if paired else 9):
        if x & 1 == y & 1 == 0 and (not paired or (x & 2, y & 2) == (0, 2)):
            return d
        x, y = sweep(x, 1), sweep(y, 1)
    raise AssertionError("missing physical read")


def delay(a, mask=BASE):
    """C parity appears on ray zero at this phase-dependent offset, 0..8."""
    return _offset(a, *_calibration(a, mask))


def window(a, mask=BASE):
    """Both raw parities appear together on rays one and zero by tick 26."""
    return _offset(a, *_calibration(a, mask), paired=True)


def pair_time(a, mask=BASE):
    """Choose a one-cell B intervention on one side of the two-tick gate."""
    _, twist = _calibration(a, mask)
    return 21 if (a % 8 == 4) ^ twist else 23
