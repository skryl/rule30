"""Divide the incoming delay by two and gate a bit carried behind its pulse."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_phase_fork_wake as wake
from research.general.grid_revisit import grid_revisit_phase_fork_xor as xor
from research.general.lamp_stop.octave_half import cycle, flight
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import effective, pair

WIDTH = 269
SEED = 0x90C26F715B6DB4AE8C7F82F4F3F6E78A05F8BBB79522B180C0CD97A3E55F4F6F3CE


def receiver():
    return cycle(SEED, WIDTH, [pair(18+i) for i in range(34)], 68)


def code(odd, d):
    return 0x51EB if odd else 0x1B0B + (int(d) << 16)


def epoch(n):
    return 14264+4097*n


def point(n):
    return -3530-5511*n


def install(requests, data, operands):
    """The receiver uses the number of slots, never their bits or the query."""
    row = xor.install(requests, data, operands)
    n = len(operands)
    t = epoch(n)
    words, clock = receiver()
    gate = cycle(24, 5, clock, 136)[0]
    a = wake.layers(0)[(24+85*n) % 34]
    strip = f"{a:03261b}{words[-t % 68]:0269b}{gate[-t % 136]:05b}"
    return Row(strip[::-1]+row.data, point(n)-5, right=row.right)


def encode(number, value):
    """The fixed 269-slot family from Half.arbitrary."""
    if number < 0 or value not in (0, 1):
        raise ValueError("nonnegative count and one payload bit required")
    k, rem = divmod(number, 270)
    requests = "0"*k+"1"
    data = "0"*k+str(int(rem == 0))
    values = [int(n >= rem) for n in range(269)]+[value]
    operands = "".join(str(a ^ b) for a, b in zip(values, values[1:]))
    return requests, data, operands


@dataclass(frozen=True)
class Contact:
    tick: int
    site: int
    head: int
    data: int
    departure: int
    word: int
    parity: int
    even_gate: int
    quotient_bit: int
    mod4_gate: int


def replay(requests, data, operands, *, flip=False, flip_digit=False, audit=False, backend="auto"):
    """Check the wake and two physical output cells on an exact light cone.

    With audit enabled every earlier effective pair at the output is also
    compared against the periodic clock. Optional flip edits the data site
    after observing it, keeping the incoming time and pulse unchanged.
    The separate flip_digit diagnostic changes the next raw delay bit.
    """
    if flip and flip_digit:
        raise ValueError("choose one diagnostic at a time")
    if "1" not in requests:
        raise ValueError("at least one request required")
    row = install(requests, data, operands)
    n = len(operands)
    k = requests.index("1")
    d, delay = int(data[k]), 270*k
    for bit in operands:
        delay += 1-d
        d ^= int(bit)
    when = epoch(n)+34*delay
    end = epoch(n)+229+68*(delay//2)
    j = point(n)
    i = j+269+when
    windows = [(when, i, 34), (end, j+end, 17),
               (end, j+end-4, 1), (end+22, j+end+17, 1)]
    if audit:
        windows.extend((t, j+t, 2) for t in range(end))
    change = (when, i+33) if flip else None
    if flip_digit:
        change = (end, j+end-4)
    engine, values = sample(row, sorted(windows), backend, flip=change)
    observed = dict(zip(sorted(windows), values, strict=True))
    raw, front, next_bit, result = (observed[w] for w in windows[:4])
    if audit:
        clock = receiver()[1]
        for t, site, width in windows[4:]:
            word = observed[t, site, width]
            if effective(int(word[::-1], 2)) != clock[(t-epoch(n)) % 68]:
                raise AssertionError(f"premature departure at {t}")
        if effective(int(front[:2][::-1], 2)) == clock[(end-epoch(n)) % 68]:
            raise AssertionError("output clock did not break")
    return engine, Contact(when, i+33, int(raw[:33][::-1], 2), int(raw[33]), end,
                           int(front[::-1], 2), int(front[5]), int(front[16]),
                           int(next_bit), int(result))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("requests")
    parser.add_argument("data")
    parser.add_argument("operands")
    parser.add_argument("--flip", action="store_true", help="change the one wake cell")
    parser.add_argument("--flip-digit", action="store_true", help="change the second delay bit")
    parser.add_argument("--audit", action="store_true", help="check all earlier ticks")
    args = parser.parse_args()
    print(*replay(args.requests, args.data, args.operands, flip=args.flip,
                  flip_digit=args.flip_digit, audit=args.audit))
