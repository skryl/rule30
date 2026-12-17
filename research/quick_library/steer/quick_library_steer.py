"""Direction from a physical AND gate, or a delayed autonomous turnaround.

All windows are sampled on one ordinary Rule 30 orbit. The inverse
calculation in turnaround() constructs initial data only.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits import orbits
from research.general.rule30.rule30 import Row, binary


PLATE = 0x616731D99CED277392FC8E7F03E9C0C217
EAST = 0xAA9C7F2A
WEST = 8
SOURCE = 0x14415285862DA
A_MASK = 0x9B00
B_MASK = 0x44000


def base(i):
    return (PLATE >> (i % 137)) & 1


def bits(x, width):
    return f"{x % (1 << width):0{width}b}"[::-1]


def strip(start, width):
    return "".join(str(base(start+i)) for i in range(width))


WEST_TAIL = strip(-137, 137)[::-1]
ALARM = strip(-53, 53) + "0"


def _evolve(x, t):
    """Leftmost retained cell advances one site right per tick."""
    for _ in range(t):
        x ^= (x >> 1) | (x >> 2)
    return x


def validate():
    """Exhaust every extension needed by each finite prefix implication."""
    for i in range(137):
        assert base(i-1) ^ (base(i) | base(i+1)) == base(i-25)
    assert not A_MASK & B_MASK
    assert sum(strip(j-53, 7) == ALARM[:7] for j in range(137)) == 1
    cases = [
        (EAST, 32, 11, 1, [(11, 44)]),
        (WEST, 4, 65, -19, [(8, 124), (11, 109), (10, 97), (4, 93),
                            (11, 79), (2, 77), (13, 59), (6, 51)]),
    ]
    for value, size, ticks, distance, checks in cases:
        head = strip(-2*ticks, 2*ticks) + bits(value, size)
        x, width = int(head[::-1], 2), len(head)
        assert sum(t for t, _ in checks) == ticks
        for dt, keep in checks:
            want = _evolve(x, dt) % (1 << keep)
            for ext in range(1 << max(0, keep+2*dt-width)):
                assert _evolve(x | (ext << width), dt) % (1 << keep) == want
            x, width = want, keep
        assert bits(x, ticks+distance+size) == head[ticks-distance:]


def gate(a, b, n=0, suffix=""):
    """The marker starts at 19*(n+1), four ticks after the gate input."""
    if a not in (0, 1) or b not in (0, 1) or n < 0:
        raise ValueError("two bits and a nonnegative distance index required")
    x = SOURCE ^ (a*A_MASK) ^ (b*B_MASK)
    return Row(bits(x, 49)+binary(suffix), 19*(n+1)-13, strip(86-136, 137)[::-1])


@lru_cache(maxsize=32)
def _program(k):
    """Pull a one-cell target difference back to the input on a finite strip.

    Coordinates in this loop label rays j at physical site j+t. The
    rightmost changed ray is fixed. Solve from right to left because
    Rule 30 is permutive in the left input.
    """
    size = 548*k+32
    raw = strip(-548*k, 548*k) + bits(EAST, 32)
    x = int(raw[::-1], 2)
    offset = 548*k
    ray = offset+1-10*k
    history = []
    for _ in range(11*k):
        history.append(x.to_bytes((size+7)//8, "little"))
        x = _evolve(x, 1)
    # At contact the target has only the direction cell complemented.
    diff = bytearray(ray+3)
    diff[ray] = 1
    low = ray
    for old in reversed(history):
        p = q = 0
        for i in range(ray, -1, -1):
            if i < low and not (p or q):
                break
            v = (old[(i+1)//8] >> ((i+1) % 8)) & 1
            w = (old[(i+2)//8] >> ((i+2) % 8)) & 1
            bit = diff[i] ^ (v | w) ^ ((v ^ p) | (w ^ q))
            p, q = bit, p
            diff[i] = bit
            if bit and i < low:
                low = i
    assert diff[ray] and low >= offset-461*k
    return "".join(str(int(c) ^ (diff[i] if i <= ray else 0))
                   for i, c in enumerate(raw))


def turnaround(k, turn=True):
    """The final observation station is fixed at zero for all k."""
    if k < 0 or turn not in (0, 1):
        raise ValueError("nonnegative step count and one command bit required")
    raw = _program(k) if turn else strip(-548*k, 548*k)+bits(EAST, 32)
    return Row(raw, 19-74*k, WEST_TAIL)


def _check(row, markers, until, hit, backend):
    windows = [(t, -53, 54) for t in range(until+1)]
    expected = {}
    for t, j, east in markers:
        word = bits(EAST, 32) if east else bits(WEST, 4)
        expected[(t, j, len(word))] = word
    windows.extend(expected)
    windows.sort()
    name, values = orbits.sample(row, windows, backend)
    reports = []
    for window, raw in zip(windows, values):
        if window in expected:
            assert raw == expected[window], (window, raw, expected[window])
        elif raw == ALARM:
            reports.append(window[0])
    assert reports == ([] if hit is None else [hit]), reports
    return name, hit


def replay_gate(a, b, n=0, suffix="", *, backend="auto"):
    """Check every marker and watch every tick up to the arrival or test bound."""
    row = gate(a, b, n, suffix)
    east = a & b
    j = 19*(n+1)
    t = 4+65*(n+1)
    markers = [(4+11*i, j+i, True) for i in range((t-4)//11+1)] if east else [
        (4+65*i, j-19*i, False) for i in range(n+2)]
    return _check(row, markers, t, None if east else t, backend)


def replay_turn(k, turn=True, *, backend="auto"):
    """Check every increment, the contact, every return step and the station."""
    row = turnaround(k, turn)
    start = 474*k+19
    t = 11*k+65*(25*k+1)
    if turn:
        markers = [(11*i, start+i, True) for i in range(k)]
        markers.extend((11*k+65*i, start+k-19*i, False) for i in range(25*k+2))
    else:
        markers = [(11*i, start+i, True) for i in range(t//11+1)]
    return _check(row, markers, t, t if turn else None, backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--gate", choices=("00", "01", "10", "11"))
    parser.add_argument("--steps", type=int, default=3)
    parser.add_argument("--escape", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    validate()
    if args.gate:
        name, hit = replay_gate(*map(int, args.gate), args.steps, backend=args.backend)
    else:
        name, hit = replay_turn(args.steps, not args.escape, backend=args.backend)
    print(f"First report at tick {hit}." if hit is not None else
          "No report through the replay horizon. Lean proves permanent silence.")
    print(f"Verified all sampled marker positions and station windows using {name}.")


if __name__ == "__main__":
    main()
