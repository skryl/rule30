"""Two pending bits with generated Rule 30 feedback through any Boolean gate."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.march_cache.moving_reel_march_cache import KEEP, field
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Command triples are (west trace, arm, constrained east trace).
FIRST = (0x3ee21c0, 0x1b9, 0x19c3f)
EMIT = (
    (0x2982015, 0x1868, 0x671fc2),  # 0
    (0x3c80150, 0xc86, 0x7fe0e),    # 1
    (0xc75416, 0x1e5a, 0x3380388),  # 2
    (0x308c09b, 0x1959, 0xe73e60),  # 3
    (0x11c4150, 0xc86, 0xc33e0e),   # 4
    (0x2fa2015, 0x1868, 0x11fc2),   # 5
    (0x313e103, 0x839, 0x8818f8),   # 6
    (0x31dd55c, 0x83f, 0x800083),   # 7
    (0x37d016, 0x860, 0x3c00f80),   # 8
    (0x2283065, 0x1802, 0x7cf00),   # 9
    (0x1b1a015, 0x1868, 0x24c1fc2), # a
    (0x357910a, 0xc86, 0x8860f0),   # b
    (0x28511d7, 0x825, 0xc20),      # c
    (0xdb070, 0xd0b, 0x3f04c0f),    # d
    (0x3276045, 0x1e5f, 0x909038),  # e
    (0x3b2015, 0x1868, 0x3841fc2),  # f
)
PAIR = (0x4f98f7, 0xaf98f7, 0xf7d8f7, 0x1598f7)
FRONT = (0xef2000, 0xa72000, 0xa0d000, 0x817000)


def instructions(program):
    return [cmd for g in program for cmd in (FIRST, EMIT[int(g, 16)], KEEP, KEEP, KEEP)]


def install(program, a, b, *, turns=None, full=False, east=""):
    n = len(program) if turns is None else turns
    if a not in (0, 1) or b not in (0, 1) or set(east) - {"0", "1"} or n < 0:
        raise ValueError("use binary inputs and nonnegative counts")
    width = 845*(2+5*n) if full else 64+39*(2+5*n)
    body = instructions(program)
    if turns is None:
        west = field([KEEP, KEEP]+body, width)
    else:
        if not body or full:
            raise ValueError("a loop needs a nonempty program and a finite replay cone")
        west = field(body, width, loop=True)
        for _ in range(2):
            q, h, e = KEEP
            data = bytearray((h >> i) & 1 for i in reversed(range(13)))
            for i in range(width-13):
                data.append(q & 1)
                q, e = (q | e) ^ (q >> 1) ^ (west[i] << 25), q
            west = data
    prefix = "".join(str(x) for x in west[::-1])
    left = "".join(str(bit(251-width-j)) for j in range(143))
    return Row(prefix+f"{0x94577+4096*a+2048*b:024b}"[::-1]+east, -width, left, "0")


class Reading(NamedTuple):
    backend: str
    history: tuple[str, ...]
    last_tick: int
    last_origin: int


def replay(program, a, b, backend="auto", *, turns=None, full=False, east="", edit=None):
    """Edit tests AND on 11 and OR on 00, after reading the named operand."""
    row = install(program, a, b, turns=turns, full=full, east=east)
    n = len(program) if turns is None else turns
    seq = program if turns is None else "".join(program[j % len(program)] for j in range(n))
    words = [KEEP, KEEP]+instructions(seq)
    m = len(words)
    flip = None
    if edit is not None:
        r, tail = edit
        if not 0 <= r < n or tail not in (0, 1):
            raise ValueError("select a round and operand 0 or 1")
        if a != b or set(seq.lower()) != ({"8"} if a else {"e"}):
            raise ValueError("diagnostic uses 11 with AND or 00 with OR")
        i = 2+5*r+1+tail
        flip = (26*i, 12-13*i)
    windows = [(26*i, -13*i-13, 37) for i in range(m+1)]
    windows += [(26*i+t, -13*i-14, 1) for i in range(m) for t in range(26)]
    name, samples = sample(row, sorted(windows), backend, flip=flip)
    records = [int(x[::-1], 2) for x in samples if len(x) == 37]
    assert "".join(x for x in samples if len(x) == 1) == "".join(
        f"{q:026b}"[::-1] for q, _, _ in words)
    assert [x & 8191 for x in records] == [h for _, h, _ in words] + [
        FIRST[1] if turns is not None else 0x20f]
    data = [x >> 13 for x in records]
    history = []
    for j in range(n+1):
        i = 2+5*j
        assert data[i] == PAIR[2*a+b]
        history.append(f"{a}{b}")
        if j == n:
            break
        assert data[i+1] == FRONT[2*a+b]
        if edit == (j, 0):
            a ^= 1
        else:
            assert (data[i+2] >> 12) & 1 == b
        if edit == (j, 1):
            b ^= 1
        a, b = b, (int(seq[j], 16) >> (2*a+b)) & 1
    return Reading(name, tuple(history), 26*m, -13*m)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="truth tables as hex digits, low bit for input 00")
    parser.add_argument("pair", choices=("00", "01", "10", "11"))
    parser.add_argument("--turns", type=int, help="repeat indefinitely and observe these rounds")
    parser.add_argument("--full", action="store_true", help="use the full finite installation")
    parser.add_argument("--edit", type=int, nargs=2, metavar=("ROUND", "OPERAND"))
    args = parser.parse_args()
    print(replay(args.program, *map(int, args.pair), turns=args.turns, full=args.full,
                 edit=tuple(args.edit) if args.edit else None))
