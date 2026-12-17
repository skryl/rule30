"""Three closed Rule 30 data wires, a Rule 110 output, and a moving local alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

COMMAND = (8080241, 5244898)
FUNCTIONS = ((42, 59, 110), (58, 42, 111))
MARKER = "0000010"


def station(bits):
    a, b, c = map(int, binary(bits))
    return word(128*a+32*b+16*c, 8)


def board(program, *, start="111", target="", east="", right="0", backend="auto"):
    """The western tape depends only on program and the desired western suffix."""
    y = 0
    for arm in binary(program):
        y = _evolve((y << 27) | COMMAND[int(arm)], 18)
    width, ticks = 27*len(program), 18*len(program)
    tape = binary(target)
    if width:
        tape = preload(tape+word(y, width), ticks, (0,), backend)
    return Row(tape+station(start)+binary(east), -len(tape), right=right)


def transition(bits, arm):
    return "".join(str(f >> int(bits, 2) & 1) for f in FUNCTIONS[int(arm)])


@dataclass(frozen=True)
class Trace:
    backend: str
    stations: tuple[str, ...]
    beats: str
    alarms: tuple[int, ...]


def replay(program, *, start="111", replace=None, target="", east="", right="0", backend="auto"):
    """Measure every vertical alarm window, including starts between command boundaries.

    An alarm time denotes the first tick of a test. The test finishes six ticks later.
    Arbitrary starts and diagnostic edits are supported, outside the alarm theorem.
    """
    row = board(program, start=start, target=target, east=east, right=right, backend=backend)
    n = len(program)
    replace = {} if replace is None else replace
    if any(i not in range(n) or len(v) != 3 or set(v)-set("-01") for i, v in replace.items()):
        raise ValueError("assign three characters from 0, 1 and -")
    flips, expected, commands = [], [], []
    states = [start]
    for i, arm in enumerate(program):
        t, j = 18*i, -9*i
        commands.append((t, j-27, 35))
        expected.append(word(COMMAND[int(arm)], 27)+station(states[-1]))
        choice = replace.get(i, "---")
        actual = "".join(x if z == "-" else z for x, z in zip(states[-1], choice))
        flips.extend((t, j+k) for x, z, k in zip(states[-1], actual, (7, 5, 4)) if x != z)
        states.append(transition(actual, arm))
    commands.append((18*n, -9*n-len(target), len(target)+8))
    expected.append(target+station(states[-1]))
    # At tick t four adjacent sites cover every active seven-tick test.
    probe = [(t, -(t//2), 4) for t in range(18*n+6)]
    windows = sorted(commands+probe)
    name, samples = sample(row, windows, backend=backend, flips=flips)
    cells = dict(zip(windows, samples, strict=True))
    for window, want in zip(commands, expected):
        if cells[window] != want:
            raise AssertionError((window, cells[window], want))
    raw = [cells[k] for k in probe]
    marks = tuple(t for t in range(18*n)
                  if all(raw[t+r][(t+r)//2-t//2] == v for r, v in enumerate(MARKER)))
    beats = "".join(s[1] for s in states)
    if start == "111" and not replace:
        triggered = tuple(18*i for i, arm in enumerate(program)
                          if arm == "1" and states[i] == "000")
        gaps = tuple(18*i for i in range(n) if beats[i:i+2] == "00")
        if marks != triggered or marks != gaps:
            raise AssertionError((marks, triggered, gaps))
    return Trace(name, tuple(states), beats, marks)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="?", default="000001000000")
    parser.add_argument("--start", default="111")
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--replace")
    args = parser.parse_args()
    replace = None if args.replace is None else {args.index: args.replace}
    print(replay(args.program, start=args.start, replace=replace))


if __name__ == "__main__":
    main()
