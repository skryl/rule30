"""Chain a three-input Rule 110 gate with replaceable physical inputs."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.scan.forward_loom_braid_scan import rule110
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

MIDDLE = (7718061, 7673154)
LAST = (368343, 375418)


def station(a):
    return word(144+2048*a, 12)


def latch(a, b):
    return word((22537 if a else 6153) if b else 30217, 15)


def board(bits, *, target="", east="", right="0", backend="auto"):
    """Read the initial A, then one B,C pair per gate."""
    n = len(binary(bits))//2
    if len(bits) != 2*n+1:
        raise ValueError("supply one initial bit followed by zero or more pairs")
    y = 0
    for b, c in zip(bits[1::2], bits[2::2]):
        y = _evolve((y << 23) | MIDDLE[int(b)], 13)
        y = _evolve((y << 20) | LAST[int(c)], 13)
    tape = binary(target)
    if n:
        tape = preload(tape+word(y, 43*n), 26*n, (0,), backend)
    return Row(tape+station(int(bits[0]))+binary(east), -len(tape), right=right)


@dataclass(frozen=True)
class Turn:
    tick: int
    origin: int
    before: str
    inputs: str
    answer: int


@dataclass(frozen=True)
class Trace:
    backend: str
    turns: tuple[Turn, ...]
    final: int


def replay(bits, *, replace=None, target="", east="", right="0", backend="auto"):
    """Optional diagnostic assignments map gate indices to strings such as '0-1'.
    A dash keeps the cell untouched. The ordinary run uses no assignments.
    """
    row = board(bits, target=target, east=east, right=right, backend=backend)
    n = len(bits)//2
    replace = {} if replace is None else replace
    if any(i not in range(n) or len(v) != 3 or set(v)-set("-01") for i, v in replace.items()):
        raise ValueError("assign three characters from 0, 1 and - at each selected gate")
    windows, flips, turns = [], [], []
    a = int(bits[0])
    for i, (b, c) in enumerate(zip(bits[1::2], bits[2::2])):
        t, j = 26*i, -17*i
        windows.extend(((t, j-23, 35), (t+9, j+1, 1),
                        (t+13, j-30, 35), (t+21, j-9, 1)))
        prior = f"{a}{b}{c}"
        chosen = replace.get(i, "---")
        sites = ((t, j+11), (t+9, j+1), (t+21, j-9))
        flips.extend(site for x, v, site in zip(prior, chosen, sites) if v not in ("-", x))
        actual = "".join(x if v == "-" else v for x, v in zip(prior, chosen))
        a = rule110(*map(int, actual))
        turns.append(Turn(t, j, prior, actual, a))
    windows.append((26*n, -17*n-len(target), len(target)+12))
    name, cells = sample(row, windows, backend=backend, flips=flips)
    for i, turn in enumerate(turns):
        x, b, c = map(int, turn.before)
        u, v, _ = map(int, turn.inputs)
        packed, mid, active, last = cells[4*i:4*i+4]
        if packed != word(MIDDLE[b], 23)+station(x):
            raise AssertionError(("entry", i))
        if int(mid) != b or int(last) != c:
            raise AssertionError(("pins", i))
        if active != word(LAST[c], 20)+latch(u, v):
            raise AssertionError(("latch", i))
    if cells[-1] != target+station(a):
        raise AssertionError("last answer or western continuation")
    return Trace(name, tuple(turns), a)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="01111111111")
    parser.add_argument("--replace", help="one assignment of A,B,C, e.g. 0-1")
    parser.add_argument("--index", type=int, default=0)
    args = parser.parse_args()
    replace = None if args.replace is None else {args.index: args.replace}
    print(replay(args.bits, replace=replace))


if __name__ == "__main__":
    main()
