"""Run any eight-state binary DFA on a fixed pair of Rule 30 backgrounds."""

from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_home.hidden_tile_holly_home import PATCH, PERIOD, SEND, load, packet, preload, stock, turn, word
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

WEST = "".join(str(stock(-j)) for j in range(101))
START = -70324
FINAL = "".join(str(stock(73+j)) for j in range(-69534, -18139)) + SPATIAL
WORD = VERTICAL + "".join(str(stock(13+10*t)) for t in range(len(VERTICAL), 69475))


@dataclass(frozen=True)
class Machine:
    init: int
    update: tuple[tuple[int, ...], tuple[int, ...]]
    accept: frozenset[int]

    def __post_init__(self):
        if (self.init not in range(8) or len(self.update) != 2
                or any(len(f) != 8 or any(i not in range(8) for i in f) for f in self.update)
                or not set(self.accept) <= set(range(8))):
            raise ValueError("expected two full maps and states in 0 through 7")

    def commands(self, w):
        test = tuple(4 if i in self.accept else 0 for i in range(8))
        return tuple(self.update[int(b)] for b in binary(w)) + (test,)


# Count ones modulo eight, labeling residue zero with 4. The use of
# state 4 while reading input tests the rejection of intermediate marks.
COUNT = Machine(4, (tuple(range(8)), (1, 2, 3, 4, 5, 6, 7, 0)), frozenset([5]))


def left(turns):
    t = PERIOD*turns + ANCHOR
    return -963 + 10*t - 101*(t//5)


@lru_cache(maxsize=3)
def terminal(n, backend):
    # n cells of the loading side needed before the final launch.
    patch = "".join(str(stock(73+j)) for j in range(1755-n, -29)) + word(PATCH, 29)
    y = preload(patch, 640, (0,), backend)
    z = load(SEND, y + "0"*1280, backend)
    if len(z) != n:
        raise AssertionError("incomplete terminal strip")
    return z


def _assemble(commands, i, backend, cone=None):
    """Install the entire patch or just its suffix inside a finite light cone."""
    if i not in range(8):
        raise ValueError("expected a state in 0 through 7")
    n = len(commands)
    a = left(n)
    # Reconstruct an extra period outside the claimed bound as a check.
    width = -a + 101 if cone is None or cone >= -a else cone
    y = terminal(width-PERIOD*n, backend)
    for f in reversed(commands):
        y = turn(tuple(f), y, backend)
    if len(y) > -a:
        if y[:101] != WEST[::-1]:
            raise AssertionError("exterior phase")
        y = y[101:]
    return Row(y + packet(i).ljust(11, "0"), -len(y), WEST, "0")


def board(commands, i, backend="auto"):
    """Return the exact finite patch with the fixed western and eastern periods."""
    return _assemble(commands, i, backend)


@dataclass(frozen=True)
class Trace:
    backend: str
    states: tuple[int, ...]
    sensor: str
    marks: tuple[int, ...]
    alarms: tuple[int, ...]


def replay(w, machine=COUNT, backend="auto", *, full=False):
    """Run one Rule 30 orbit. The source trace is evaluated only for comparison."""
    fs = machine.commands(w)
    end = PERIOD*len(fs) + ANCHOR
    stop = end + len(WORD) + 202
    row = _assemble(fs, machine.init, backend, cone=None if full else stop-SENSOR)
    windows = [(t, SENSOR, 1) for t in range(stop)]
    for k in range(len(fs)+1):
        tick = PERIOD*k
        windows.extend(((tick, 4, 4), (tick+ANCHOR, START, len(FINAL))))
    windows.sort(key=lambda a: a[0])
    name, samples = sample(row, windows, backend)
    column = "".join(v for v in samples if len(v) == 1)
    states = tuple(int(v[0]+v[2]+v[3], 2) for v in samples if len(v) == 4)
    panels = [v for v in samples if len(v) == len(FINAL)]
    expected = [machine.init]
    for f in fs:
        expected.append(f[expected[-1]])
    if tuple(expected) != states:
        raise AssertionError((states, expected))
    for k, (i, panel) in enumerate(zip(states, panels)):
        if column[PERIOD*k+MARK] != str(int(i != 4)):
            raise AssertionError(("pulse", k))
        if (panel == FINAL) != (i == 4 and k == len(fs)):
            raise AssertionError(("spatial", k))
    marks = tuple(positions(column, VERTICAL))
    alarms = tuple(positions(column, WORD))
    if marks != tuple(PERIOD*k+ANCHOR for k, i in enumerate(states) if i == 4):
        raise AssertionError(("marks", marks))
    if alarms != ((end,) if states[-1] == 4 else ()):
        raise AssertionError(("vertical", alarms))
    if column[end+327:-101] != column[end+428:]:
        raise AssertionError("clock failed to recover")
    return Trace(name, states, column, marks, alarms)


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="binary input, accepted when the number of ones is 1 modulo 8")
    parser.add_argument("--full", action="store_true", help="materialize the entire finite patch")
    args = parser.parse_args()
    out = replay(args.bits, full=args.full)
    print(f"{out.backend}, one orbit, {len(args.bits)} input bits")
    print("tick      state    next    missing high    final word starts")
    for k, i in enumerate(out.states):
        t = PERIOD*k
        cmd = (args.bits+"?–")[k]
        missing = str(t+MARK) if t+ANCHOR in out.marks else "–"
        alarm = str(t+ANCHOR) if t+ANCHOR in out.alarms else "–"
        print(f"{t:7d}   {i:03b}       {cmd}     {missing:>7}         {alarm:>7}")


if __name__ == "__main__":
    main()
