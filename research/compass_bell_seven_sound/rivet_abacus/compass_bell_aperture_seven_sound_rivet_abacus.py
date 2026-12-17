"""Unbounded cyclic-tag displays and the fixed 0010 alarm on the Canal."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.rivet_tally.compass_bell_aperture_seven_sound_rivet_tally import BASE, Clock, Observation
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

PROGRAM = Program(("0", "0", "1", "001", "00", "1", "001"))
OFFSETS = (51, 59, 123, 179, 219, 243, 283)
WEST = "".join(str(c >> 8 & 1) for c in COLUMNS)


def span(m):
    if m <= 0 or m % 7:
        raise ValueError("use a positive multiple of seven blocks")
    return 8*((m+2)//4)+4


def sender(m):
    return 533*span(m)


def first(m):
    return 1677*span(m)+30


def spacing(m):
    return 1024+2*first(m)


def place(m, j):
    return 656*(m-j)


def request(m, j):
    return first(m)-159-2064*(m-j)


def date(m, k):
    if k < 0:
        raise ValueError("negative command")
    if k == 0:
        return 0
    if k <= 7*m+3:
        q, r = divmod(k-1, 7)
        return 512*q+OFFSETS[r]
    if k < 7*m+6:
        return 1024*(m+k-(7*m+3))+67
    if k < 8*m+7:
        return request(m, k-(7*m+6))
    q, r = divmod(k-(8*m+7), 7)
    return first(m)+13*q+r


def board(bits, word):
    """Literal input pins with a single buffer size fixed by the block count."""
    m = len(binary(word))
    if len(binary(bits)) != 2:
        raise ValueError("expected two input pins")
    width = spacing(m)
    seed = BASE + (int(bits[0]) << 10) + (int(bits[1]) << 16)
    segments = [seed] + [2 + (int(u) << 4) for u in word]
    return Row("".join(f"{z:0{width}b}"[::-1] for z in segments), sender(m)+1, WEST)


def bit(x, i):
    return str(x >> i & 1)


def inv(x, i):
    return str(1-(x >> i & 1))


def slot(c, b):
    return b if c == "1" else ""


def display(k, pins, flags, receiver):
    """Bit zero is the sender+1 ray, the start of a flag, or site -11."""
    m = len(flags)

    def tap(i):
        return bit(pins, i-1)

    def raw(i):
        z = flags[i]
        return "".join(bit(z, r) for r in (5, 6, 7, 8, 4))+inv(z, 4)+bit(z, 9)

    def output(i, n=7):
        z = flags[i]
        return ((slot(bit(z, 2), bit(z, 5)) if n >= 5 else "") +
                (slot(bit(z, 0), bit(z, 6)) if n >= 6 else ""))

    def deck(i):
        return "".join(raw(j) for j in range(i, m))

    def store(i, n):
        return "".join(output(j) for j in range(i, i+n))

    def local(*positions):
        return "".join(bit(receiver, 11+i) for i in positions)

    if k == 0:
        return tap(11)+tap(17)+tap(22)+deck(0)
    hi, lo = tap(29), tap(30)
    a = slot(inv(pins, 10), lo)
    b = slot(tap(17), lo)
    if k == 1:
        return tap(17)+hi+deck(0)+a
    if k == 2:
        return hi+deck(0)+a+b
    if k < 7*m+3:
        i, r = divmod(k-3, 7)
        return raw(i)[r:]+deck(i+1)+a+b+hi+store(0, i)+output(i, r)
    if k == 7*m+3:
        return a+b+hi+store(0, m)
    if k == 7*m+4:
        return (slot(tap(10), lo)+slot(inv(pins, 8), hi)+store(0, m) +
                slot(tap(9), lo)+slot(tap(9), lo)+slot(tap(9), hi))
    if k == 7*m+5:
        return (slot(tap(10), hi)+store(0, m)+slot(inv(pins, 9), lo) +
                slot(inv(pins, 9), tap(9)))
    if k < 8*m+7:
        j = k-(7*m+6)
        return store(j, m-j)+inv(receiver, 11+place(m, j)+50)
    r = (k-(8*m+7)) % 7
    if r == 0:
        return local(-3, -2, -1) if local(0) == "1" else ""
    return local(*((0, -1), (0,), (0,), (0, -2, -1), (-2, 0), (-1,))[r-1])


def source_tapes(bits, word, size, flips=()):
    """Independent tag replay, optionally substituting just the last symbol."""
    tape = bits+"1"+"".join("0000"+u+str(1-int(u))+"0" for u in word)
    out = []
    for k in range(size):
        if k-(7*len(word)+6) in flips:
            tape = tape[:-1]+str(1-int(tape[-1]))
        out.append(tape)
        if not tape:
            break
        tape = next_tape(tape, k % 7)
    return tuple(out)


def next_tape(tape, phase):
    return tuple(PROGRAM.states(tape, 1, phase))[1][1]


class Probe(NamedTuple):
    index: int
    tick: int
    site: int
    before: int
    after: int


class Result(NamedTuple):
    receiver: Observation
    tapes: tuple[str, ...]
    probes: tuple[Probe, ...]


def replay(bits, word, flips=(), cycles=2):
    """Exact finite cones. All regions are sampled from the same installation."""
    initial = board(bits, word)
    m = len(word)
    if cycles < 0 or any(j < 0 or j > m for j in flips):
        raise ValueError("invalid cycle count or comparison index")
    s, width = sender(m), spacing(m)
    through = first(m)+max(19, 13*cycles)
    # Full cone for all contacts and the two every-tick detectors.
    lo, hi = -11-through, s+50+through
    row = int("".join(str(initial[i]) for i in range(hi, lo-1, -1)), 2)
    mask = (1 << (hi-lo+1))-1
    # Separate exact right-moving cones for all pin and zero-slot reads.
    moving = [int(initial.data[i:i+width][::-1], 2)
              for i in range(0, len(initial.data), width)]
    clock = Clock()
    probes, tapes = [], []
    checks = {request(m, j): j for j in range(m+1)}
    k = 0
    for t in range(through+1):
        if t in checks:
            j = checks[t]
            site = place(m, j)+50
            before = row >> (site-lo) & 1
            if j in flips:
                row ^= 1 << (site-lo)
            probes.append(Probe(j, t, site, before, row >> (site-lo) & 1))
        cells = row >> through
        clock.step(t, cells)
        if (not tapes or tapes[-1]) and t == date(m, k):
            if 0 < k <= 8*m+6:
                if any(z & 5 not in (1, 4) for z in moving[1:]):
                    raise AssertionError("expected complementary flags")
            tapes.append(display(k, moving[0], moving[1:], cells))
            k += 1
        if t < request(m, m):
            if t+1 == date(m, k) and any(z & 5 for z in moving[1:]):
                raise AssertionError("write indicator already occupied")
            moving = [z ^ ((z >> 1) | (z >> 2)) for z in moving]
        row = ((row << 1) ^ (row | (row >> 1))) & mask
    return Result(clock.result(), tuple(tapes), tuple(probes))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="01")
    parser.add_argument("word", nargs="?", default="1010010")
    parser.add_argument("--flip", type=int, nargs="*", default=[])
    args = parser.parse_args()
    r = replay(args.bits, args.word, args.flip)
    assert r.tapes == source_tapes(args.bits, args.word, len(r.tapes), args.flip)
    for j, w in enumerate(r.tapes):
        print(f"{j:4}  {date(len(args.word), j):7}  {w or 'empty'}")
    for p in r.probes:
        print(p)
    print("first 0010", r.receiver.horizontal, "first 00100", r.receiver.vertical)


if __name__ == "__main__":
    main()
