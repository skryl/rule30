"""Replay four independent counts controlling a separately loaded register."""

from argparse import ArgumentParser

from research.coupler.stripe_switch.coupler_stripe_switch import BASE, boundary
from research.coupler.stripe_switch.coupler_stripe_switch_arrival import sheet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# Every packet starts at 140 within a block. No operand enters the choice.
PACKET = (0, 3, 5, 6)
TOKENS = ("000011011110", "011001001000", "101111011001", "111001100010")
GATES = ("invert", "CNOT", "negative CNOT", "hold")
LAST = ("NAND", "AND", "NOR", "r OR NOT s")


def slots(counts, width):
    if len(counts) != 4 or min(counts) < 0 or width < 3:
        raise ValueError("expected four nonnegative counts and width at least three")
    return {(4*n+i+1) << width: PACKET[i] for i, n in enumerate(counts)}


def load(entries, word):
    """Put the string on sites 307, 306, 305, ... in that order."""
    if len(word) < 3 or set(word)-{"0", "1"} or any(j < 1 for j in entries):
        raise ValueError("expected three or more literal bits and positive slots")
    start = 308-len(word)
    data = sheet(entries).data if entries else BASE
    return Row(word[::-1]+data[308:], start, boundary(start-1, -1), BASE)


def first(frames):
    """Read a comoving window. The last twelve sites alone trigger output."""
    for t, frame in enumerate(frames):
        if frame[-12:] in TOKENS:
            if t+12 >= len(frames):
                raise ValueError("missing receiver output")
            p = int(frame[-12:-10], 2)
            if frame[-12:] != TOKENS[p]:
                raise AssertionError("opcode mismatch")
            a, b, c = map(int, frames[t+11][-15:-12][::-1])
            d = int(frames[t+12][-15])
            if d != c ^ (a | b):
                raise AssertionError("bad propagation")
            return t, p, a, b, c, d
    return None


def check(word, lane):
    r, s, z = map(int, word[:3])
    b = s ^ (1, r, 1-r, 0)[lane]
    c = z ^ (s, r ^ s, r, 1-r)[lane]
    d = z ^ (1-(r & s), r & s, 1-(r | s), r | (1-s))[lane]
    return r, b, c, d


def run(entries, word, stop, backend):
    row = load(entries, word)
    windows = ((t, t+row.start, len(word)+12) for t in range(stop+1))
    return sample(row, windows, backend)


def replay(counts, word, backend="auto"):
    entries = slots(counts, len(word))
    # Allocate enough light cone for all four possible choices.
    engine, frames = run(entries, word, 490*max(entries)+1, backend)
    report = first(frames)
    rank = min(4*n+i for i, n in enumerate(counts))
    stride = 490 << len(word)
    p = rank % 4
    t = stride*(rank+1)
    expected = (t-11, p, *check(word, p))
    if report != expected:
        raise AssertionError((report, expected))
    for i in range(rank+1):
        if frames[stride*i][:-12] != word[::-1]:
            raise AssertionError(("register missing", i))
    return engine, report


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, default=[1, 0, 0, 0])
    parser.add_argument("--word", default="110", help="r, s, z, then optional farther bits")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, (t, p, a, b, c, d) = replay(args.counts, args.word, args.backend)
    print(f"{engine}  first hit at {t}  {TOKENS[p]}  {GATES[p]}")
    print(f"tick {t+11}  r,s,z = {a},{b},{c}")
    print(f"tick {t+12}  z XOR {LAST[p]} = {d}")


if __name__ == "__main__":
    main()
