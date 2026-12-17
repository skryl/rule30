"""One fixed binary CTS scanning both growing ends of a Rule 30 row."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_bell.seven_well import compass_bell_aperture_seven_well as well


def window(d, bits, k=None):
    """Site -d agrees with the western checker. Include two right blanks."""
    m = len(bits)
    if d < 0 or d+6 > m or any(x not in (0, 1) for x in bits):
        raise ValueError("invalid window")
    if bits[0] != 1-d % 2 or any(bits[-2:]):
        raise ValueError("incorrect margins")
    if k is None:
        k = m.bit_length()
    if k < (m-1).bit_length():
        raise ValueError("insufficient clock")
    return well.Frame(k, 28, tuple(x+2*(i <= d+2) for i, x in enumerate(bits)))


def prepare(n, m, k=None):
    if min(n, m) < 0:
        raise ValueError("negative parameter")
    return window(2*n, (1,)+(0,)*(2*n+2*m+2)+(1, 0, 0), k)


def ones(frame):
    """Positions of the one heads in the literal binary tape."""
    i = 0
    for code in well.tokens(frame):
        yield i+code
        i += well.width(code)


def decode(positions):
    """Extract the data digits from raw positions in a prepared tape."""
    result = []
    for i in positions:
        code = i % well.BASE
        if code >= 20:
            j = (code-20) % 58
            if j >= 10 and (j-10) % 3 == 0:
                result.append((j-10)//12)
    return tuple(result)


def row(data):
    """Return left tail, start, literal data and right tail."""
    d = max(0, sum(x >= 2 for x in data)-3)
    return (0, 1), -d-d % 2, (1,)*(d % 2)+tuple(x & 1 for x in data), (0,)


def cell(a, b, c):
    if b < 2 <= c:
        return (2+(1 ^ (c & 1)),)
    if a < 2 <= b:
        a = b ^ 1
    if b >= 2 > c and (a | b) & 1 == 0:
        return -3, -1-c, -4
    return ((b & 2)+((a ^ (b | c)) & 1),)


@lru_cache(maxsize=None)
def appendant(phase):
    """Use Well's scanner with Shore's constant time tag and final pass."""
    p, code = divmod(phase, well.BASE)
    if code < 20 or p % 2 == 0:
        return well.appendant("X", phase)
    i = (code-20) % 58
    if i == 1:
        pad = well._dc(28, 0, 0)+2
        return pad, pad, 22+58*28+p
    if i < 10 or (i-10) % 3 != 1:
        return well.appendant("X", phase)
    x, y = divmod((i-10)//3, 4)
    z = (p//2+y) % 4
    result = cell((x-2*z+y) % 4, (x-z) % 4, x)
    return tuple(-1-q if q < 0 else well._dc(28, q, q)+2 for q in result)


def direct(frame):
    """Execute the binary program skipping only runs of zero heads."""
    k, t, data = frame
    n = 2 << k
    if t != 28 or n > 4096 or len(data) > n//2:
        raise ValueError("use a Shore frame with a sufficient clock and k <= 11")
    word = well.tokens(frame)
    elapsed = 0
    pulse = None
    for _ in range(3*(n-1)):
        emitted = []
        for code in word:
            phase = (elapsed+code) % well.PHASES
            if phase < 2:
                if pulse is not None:
                    raise AssertionError("duplicate ticket")
                pulse = well.Pulse(phase, 2+phase, elapsed+code)
            emitted.extend(appendant(phase))
            elapsed += well.width(code)
        word = emitted
    result = well.Frame(k+1, 28, tuple((a-30-58*28)//15 for a in word[2*n+1:-1]))
    if tuple(word) != well.tokens(result) or elapsed % well.PHASES:
        raise AssertionError("bad epoch boundary")
    return result, pulse, elapsed


def advance(frame, timed=False):
    """Apply the last pass. Include ticket overhead when counting raw steps."""
    k, _, data = frame
    result = []
    elapsed = well.cost(frame) if timed else None
    a = b = 0
    pulse = None
    for c in data:
        update = cell(a, b, c)
        if len(update) == 3:
            phase = -1-update[1]
            offset = None
            if timed:
                elapsed += 24*well.BASE
                suffix = well.BASE*(8*(len(data)+2-len(result))+24)
                offset = elapsed-suffix+phase
            pulse = well.Pulse(phase, 2+phase, offset)
            result.append(2+phase)
        else:
            result.append(update[0])
        a, b = b, c
    result.extend((0, 0))
    return well.Frame(k+1, 28, tuple(result)), pulse, elapsed


def replay(frame, ticks, timed=False):
    """Verify each binary epoch against an independent physical orbit."""
    if ticks < 0:
        raise ValueError("negative tick count")
    d = sum(x >= 2 for x in frame.data)-3
    radius = d+2*ticks+8
    x = sum(1 << (i+radius) for i in range(-radius, -d) if i % 2 == 0)
    x |= sum((q & 1) << (radius+i-d) for i, q in enumerate(frame.data))
    now = 0
    for t in range(ticks):
        if x >> (radius-d) != sum((q & 1) << i for i, q in enumerate(frame.data)):
            raise AssertionError(f"row disagrees at time {t}")
        if any((q >= 2) != (i <= d+2) for i, q in enumerate(frame.data)):
            raise AssertionError(f"misaligned site at time {t}")
        sensor = (x >> (radius+1)) & 7
        frame, pulse, elapsed = advance(frame, timed=timed)
        if (None if pulse is None else pulse.phase) != (sensor//4 if sensor % 4 == 0 else None):
            raise AssertionError(f"pulse disagrees at time {t}")
        if timed:
            if pulse:
                pulse = pulse._replace(index=now+pulse.index)
            now += elapsed
        yield pulse
        x = (x << 1) ^ (x | (x >> 1))
        d += 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("--ticks", type=int, default=16)
    parser.add_argument("--timed", action="store_true")
    args = parser.parse_args()
    for i, ticket in enumerate(replay(prepare(args.n, args.m), args.ticks, args.timed)):
        print(i, ticket)
