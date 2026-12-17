"""Replay the one-site and stationary Rule 30 marker experiments."""
import argparse

from research.general.packets.relay import packed
from research.general.right_memory.right_memory import clock, COMMAND, RESPONSE
from research.general.round_trip.round_trip import controller, PATTERN

STRIDE = 232704
INCOMING = (
    {130, 1666, 3202, 3714, 4226, 5762, 6274, 7298, 7810},
    {87, 215, 599, 983, 1111, 1751, 2135, 3031, 3159, 3287, 3671,
     4183, 4311, 4695, 5079, 5207, 5847, 6359, 6743, 7127, 7255, 7767},
)


def background(width):
    period = "".join(map(str, clock()))
    return packed(("1" + period*(width//101 + 1))[:width])


def physical(left, width, data):
    result = int(format(left, f"0{width}b")[::-1], 2)
    return result | (4521 + 4*(1-data)) << width


def marker(bit, n):
    """Flip just site -12161-232704*n. Directly simulate the causal cone."""
    k = 1350 + 25856*n
    distance = STRIDE*n + 12161
    width = distance+22
    left = background(width)
    assert left >> distance & 1
    x = physical(left ^ (1 << distance), width, bit)
    seen = []
    for t in range(10*k+27):
        j = width-1-t + t//10
        if t <= 10*k:
            if x >> (j-11) & 4095 == int(format(0xb63, "012b")[::-1], 2):
                seen.append(t)
        if t == 10*k:
            assert x >> (j-32) & ((1 << 33)-1) == packed(format(0xeb528b63, "033b"))
        if t <= 10*k+2 and t % 10 == 2:
            assert x >> (j+1) & 1 == bit
        if t == 10*k+26:
            incoming = x >> (width-1-t+k-6) & 8191
            assert incoming in INCOMING[1-bit]
            break
        x ^= (x >> 1) | (x >> 2)
    assert seen == [10*k]
    return dict(data=bit, flip=-distance, first_contact=seen[0],
                inverted_sample=(10*k+26, k-6, incoming & 1))


def cycles(width, offset, initial):
    """Construct the 256 packed lanes and the 1010 two-bit control values."""
    columns = []
    u, v = COMMAND, RESPONSE[0]
    for _ in range(101):
        columns.append(u)
        w = (u >> 1) ^ (u | v)
        u, v = w ^ ((w & 1) << 9), u

    def col(r, t):
        return columns[r % 101] >> t & 1

    stream = 0
    for q in range(101):
        for t in range(10):
            j = 9*(101-q)+offset-t
            stream |= (col(j-2, t)+2*col(j-1, t)) << (2*(10*q+t))
    lanes, x = 0, initial
    for i in range(256):
        lanes |= x << ((width+2)*i)
        for t in range(1010):
            z = x*4 + (stream >> (2*t) & 3)
            x = (x ^ (z | z >> 1)) & ((1 << width)-1)
            if width == 22 and i == 13 and t == 369:
                assert x == 0xeb528b63 >> 11
    assert x == initial
    return hex(lanes), hex(stream)


def stationary(s):
    """Apply each active block independently and watch the stationary word."""
    n = s.find("1")
    last = n if n >= 0 else len(s)-1
    m = (1 << last)-1
    k = 6*m+8
    deadline = 70*m+100
    width = 70*((1 << (len(s)-1))-1)+115
    left = background(width)
    for r, active in enumerate(s):
        if active == "1":
            a = (1 << r)-1
            end = 70*a+115
            mask = (1 << end)-(1 << (54*a+77))
            change = controller(end, 6*a+8, a)
            left ^= (left ^ change) & mask
    x = physical(left, width, 0)
    alarm = packed(PATTERN)
    hits, marks = [], []
    for t in range(deadline+1):
        j = width-1-t
        if x >> (j-14) & 65535 == alarm:
            hits.append(t)
        if t <= 10*k and x >> (j+t//10-5) & 63 == 48:
            marks.append(t)
        if t <= 10*k+2 and t % 10 == 2:
            assert x >> (j+t//10+1) & 1 == 0
        if n >= 0 and 10*k+20 <= t and t % 10 == 0:
            assert x >> (j+6*((deadline-t)//10)+1) & 1 == 1
        x ^= (x >> 1) | (x >> 2)
    assert marks == ([10*k] if n >= 0 else [])
    if n < 0:
        assert not hits
    else:
        assert hits[-1] == deadline
        assert all(54*m+63 <= t < 10*k+20 for t in hits[:-1])
    return dict(switches=s, until=deadline, contacts=marks, reports=hits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slot", type=int, default=0)
    parser.add_argument("--switches", default="000101")
    parser.add_argument("--lanes", action="store_true")
    args = parser.parse_args()
    if args.slot < 0 or not args.switches or set(args.switches)-set("01"):
        parser.error("use a nonnegative slot and a nonempty binary switch string")
    for a in [(23, 5, 0x3ec0f4), (22, 41, 0x1e943c)]:
        pair = cycles(*a)
        if args.lanes:
            print(*pair, sep="\n")
    for b in [0, 1]:
        print(marker(b, args.slot))
    print(stationary(args.switches))
