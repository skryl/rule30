"""An eight-cell autonomous register and its first downstream bit."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def encode(state, mode=1, output=0):
    """Pack sites -1 through 7, with state given in ABCD order."""
    a, b, c, d = state
    if any(x not in (0, 1) for x in (*state, mode, output)):
        raise ValueError("use binary inputs")
    return f"{output}{d}{c}1{b}{a}00{mode}"


def step(state, mode, output):
    a, b, c, d = state
    return (a ^ mode, b ^ (mode & (1 ^ a)), c ^ (a & b), d ^ (c & (a | b))), output ^ (c == d)


def run(state=(0, 0, 0, 0), mode=1, rounds=16, output=0, backend="auto"):
    """Read and check every register, including the spacer and code."""
    if rounds < 0:
        raise ValueError("negative round count")
    row = Row(encode(state, mode, output), start=-1)
    windows = [(2*n, 2*n-1, 9) for n in range(rounds+1)]
    _, raw = sample(row, windows, backend)
    for (t, _, _), word in zip(windows, raw):
        assert word == encode(state, mode, output)
        yield t, state, output, word
        state, output = step(state, mode, output)


def compare(c=0, d=0, periods=0, backend="auto"):
    """Undo just the write to C. Both D and E must change two ticks later."""
    t, state, output, raw = list(run((0, 0, c, d), 1, periods*16+2, 0, backend))[-1]
    other = (state[0], state[1], c, state[3])
    assert [j for j, (x, y) in enumerate(zip(raw, encode(other, 1, output))) if x != y] == [2]
    normal, altered = (list(run(s, 1, 1, output, backend))[-1] for s in (state, other))
    assert normal[1][:2] == altered[1][:2]
    assert normal[1][3] != altered[1][3] and normal[2] != altered[2]
    return t+2, normal[3], altered[3]


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits", nargs="?", default="0000", help="four input bits ABCD")
    p.add_argument("--hold", action="store_true", help="keep A and B fixed")
    p.add_argument("--steps", type=int, default=16)
    p.add_argument("--compare", action="store_true", help="undo C at tick 4 with AB=00")
    args = p.parse_args()
    if len(args.bits) != 4 or set(args.bits) - {"0", "1"} or args.steps < 0:
        p.error("supply four bits and a nonnegative step count")
    if args.compare and (args.hold or args.bits[:2] != "00"):
        p.error("comparison requires the cycling program with AB=00")
    state = tuple(map(int, args.bits))
    print("tick  ABCD  E  physical cells")
    for t, s, e, word in run(state, int(not args.hold), args.steps):
        print(f"{t:4d}  {''.join(map(str, s))}  {e}  {word}")
    if args.compare:
        tick, a, b = compare(*state[2:])
        print(f"At tick {tick} the original {a} and the edited {b} differ at E, D and C.")
