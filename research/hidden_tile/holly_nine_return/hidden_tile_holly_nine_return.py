"""Replay the nine-state stationary return as one Rule 30 orbit."""
from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, PHASES, SPIN, WIDTHS, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.hidden_tile.holly_nine.hidden_tile_holly_nine import DELAY, SEND
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PERIOD = 12287
DEPTH = 1031
DIST = 592+9*DEPTH
DATE = 511+10*DEPTH
FACE = (0x751e20912ef176a930bb218e8dc1d26857a9a1ad6730aada066522a76b72cdba94558ee3574f857ccdaf85c1c8c38f8e80d6a2035eb1612dd9f3d19665043338c0416ac666f88c3ebc)
LAND = (296896,)+(SPIN,)*4
SECOND = (63118, 7923)+(SPIN,)*4
ALTERNATE = (8, 4, 2, 7, 5, 3, 0, 1, 6)
MESSAGE = (3192531, 16355134, 5588928, 16308430, 15509944, 11649211,
           14860555, 12249271, 13543212)
ARRIVE = (6, 2, 0, 8, 7, 3, 1, 5, 4)
ACT = ((1, 2, 3, 4, 5, 6, 7, 8, 0), (8, 0, 5, 1, 6, 7, 4, 2, 7),
       (1, 6, 5, 4, 0, 5, 7, 3, 8))
# Each instruction uses ten commands in addition to the common route.
# Digits 0 to 5 split five spins around the ordinary landing.
# Digit 8 uses a second landing and four spins afterward.
OPS = tuple(((0,)*j, (0,)*(5-j)) for j in range(6)) + (((), (1,)), ((1,), ()), ((), (0,)*4))


def advance(code, i):
    for k in code:
        i = ACT[k][i]
    return i


def expand(code):
    return tuple(q for k in code for q in COMMANDS[k])


def packet(i):
    return word(PHASES[i], WIDTHS[i])


@lru_cache(maxsize=1)
def clock():
    z = FACE | (2 << 585)
    pairs = []
    for _ in range(449):
        pairs.append(z & 3)
        z ^= (z >> 1) | (z >> 2)
    return tuple(pairs)


@lru_cache(maxsize=24)
def turn(op, future="", backend="auto"):
    if op not in range(len(OPS)):
        raise ValueError("expected an instruction between 0 and 8")
    return pack_turn(*OPS[op], op == 8, future, backend)


def pack_turn(pre, post, alternate, future="", backend="auto"):
    """Preload one equal-time visit, optionally with the second landing."""
    pre, post = expand(pre), expand(post)
    landing = SECOND if alternate else LAND
    if len(pre)+len(landing)+len(post) != 10:
        raise ValueError("the landing and its surrounding commands must total ten")
    y = load(landing+post, future, backend)
    y = preload(y, 449, clock(), backend)
    rim = tuple(stock(13+11*t-DIST-2)+2*stock(13+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 585)[:583], DATE, rim, backend)
    plate = "".join(str(stock(13+i)) for i in range(-DIST-2, -24))
    y = preload(y+plate+word(0xbbab41, 24), 640, (0,), backend)
    y = load(pre+SEND, y+"0"*1280, backend)
    assert len(y) == PERIOD+len(future)
    return y


def board(program, i, *, backend="auto", right="0"):
    if i not in range(9):
        raise ValueError("choose a phase between 0 and 8")
    y = ""
    for op in reversed(program):
        y = turn(op, y, backend)
    return Row(y+packet(i), -len(y), right=right)


def replay(program, i=0, *, backend="auto", right="0"):
    """Check the signal, the receiver message and the phase at every visit."""
    program = tuple(program)
    row = board(program, i, backend=backend, right=right)
    windows = [(0, 0, len(packet(i)))]
    expected = [packet(i)]
    for k, op in enumerate(program):
        pre, post = OPS[op]
        steps = len(expand(pre))
        j = advance(pre, i)
        tick = k*PERIOD+13*steps
        windows.append((tick+1398+10*DEPTH+9*DELAY[j], DEPTH-835+11*DELAY[j]-6*steps, 1))
        expected.append("0")
        windows.append((tick+1847+10*DEPTH, DEPTH-971-6*steps, 24))
        expected.append(word(MESSAGE[j], 24))
        i = advance(post, (ALTERNATE if op == 8 else ARRIVE)[j])
        windows.append(((k+1)*PERIOD, 0, len(packet(i))))
        expected.append(packet(i))
    actual, values = sample(row, windows, backend)
    if values != expected:
        raise AssertionError(next((w, x, y) for w, x, y in
                                  zip(windows, values, expected) if x != y))
    phases = {packet(j): j for j in range(9)}
    return actual, tuple(phases[s] for s in values[::3])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int)
    parser.add_argument("program", help="instruction digits between 0 and 8")
    args = parser.parse_args()
    try:
        actual, seq = replay(tuple(map(int, args.program)), args.phase)
    except ValueError as exc:
        parser.error(str(exc))
    print("tick   phase  first  second")
    for k, i in enumerate(seq):
        a, b = divmod(i, 3)
        print(f"{k*PERIOD:6d} {i:5d} {a:6d} {b:7d}")
    print(actual)


if __name__ == "__main__":
    main()
