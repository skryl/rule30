"""One five-phase digit sweep in a single binary Rule 30 orbit."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass_bell_seven_sound.current.compass_bell_aperture_seven_sound_current import PLATE
from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

WEST = "".join(str(x & 1) for x in COLUMNS)


def block(r):
    if r not in range(5):
        raise ValueError("expected a digit from zero to four")
    return "0"*r+"1"+"0"*(4-r)


def move(s):
    return "00"*(s % 5)+"11"*(4-s % 5)


def glyph(enable, shift):
    return move(shift-1)+("00011" if enable else "11000")*5+move(1-shift)


def job(payload, r):
    label = "".join("110" if c == "1" else "011" for c in block(r))
    tail = "".join(glyph(r == 4, a) for a in payload)
    return label+glyph(r < 3, 0)+tail+move((0, 2, 0, 1, 0)[r])


def program(payload, state, tape):
    for r in (*payload, state):
        block(r)
    return move(state+1)+"".join(job(payload, r) for r in tape)


def origin(count):
    return 41*(196+39*count+6+7)+33+18*count+2


@lru_cache(maxsize=6)
def install(commands, backend="auto"):
    """Periodic west and a fixed sender on the right, as in RelayGate.Mark."""
    count = len(commands)
    terminal = 196+39*count+6
    base = 41*(terminal+7)
    high = 0
    for c in commands:
        for op in SLOTS[int(c)]:
            high = _evolve((high << 19) | op, 13)
    high = _evolve((high << 8) | 80, 6)
    width = 57*count+8
    wall = "".join(str((COLUMNS[i % 533] >> 6) & 1)
                   for i in reversed(range(base-terminal)))
    end = wall+f"{PLATE:032b}"[::-1]+f"{high:0{width}b}"[::-1]
    west = inverse(terminal-196, end, backend)
    east = f"{PACKETS[3]:07b}"[::-1]+f"{_evolve(0xa111, 196):016b}"[::-1]
    data = inverse(196, west+east, backend)
    assert len(data) == 8430+1617*count
    return Row(data, 1, WEST)


def requests(m, n):
    """Fixed addresses for n old digits and m payload digits."""
    stride = 64+41*m
    zero = origin(8+n*stride)
    for i in range(n+1):
        j = 8+i*stride
        yield 196+39*j, zero-18*j, 8
        if i == n:
            break
        for k in range(5):
            d = j+3*k
            yield 196+39*d, zero-18*d-1, 1
        for q in range(m+1):
            for k in range(5):
                d = j+23+41*q+5*k
                yield 204+39*d, zero-18*d-1, 1


def decode(bits, m, n):
    """Decode physical phase packets and one-hot blocks, independent of all five rules."""
    it = iter(bits)
    states, labels, slots = [], [], []
    words = {block(r): r for r in range(5)}
    for i in range(n+1):
        states.append(PACKETS.index(int(next(it)[::-1], 2)))
        if i == n:
            break
        labels.append(words["".join(next(it) for _ in range(5))])
        slots.append(tuple("".join(next(it) for _ in range(5)) for _ in range(m+1)))
    if next(it, None) is not None:
        raise ValueError("extra sample")
    return states, labels, slots, [words[w] for group in slots for w in group if w != "00000"]


def replay(payload, state, tape, backend="auto"):
    commands = program(payload, state, tape)
    x = install(commands, backend)
    m, n = len(payload), len(tape)
    mode, bits = sample(x, requests(m, n), backend)
    return mode, decode(bits, m, n)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", help="digits 0 to 4")
    parser.add_argument("state", type=int)
    parser.add_argument("tape", help="digits 0 to 4")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, (phases, old, groups, new) = replay(list(map(int, args.payload)), args.state,
                                             list(map(int, args.tape)), args.backend)
    print(name, "input", old, "write phases", phases)
    for a, g in zip(old, groups):
        print(block(a), "->", *g)
    print("output", new, "final phase", phases[-1])
