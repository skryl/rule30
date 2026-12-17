"""A stationary NOR aperture and a delay line for its first report.

The four-tick socket receives only one installed Bell launch. A launch
is taken from rays 10 through 58 of the Bell seed. Every subsequent tick
is an ordinary Rule 30 step on the new board, with no boundary forcing.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.pilot.watch_head_pilot import BASE, P

BLOCK = f"{0xc87:012b}"[::-1]
LABELS = (0, 10, 1, 4, 3)


@lru_cache(maxsize=None)
def wall(period):
    """Solve the western columns from the desired station history."""
    if period < 3:
        raise ValueError("period must be at least three")
    here = tuple(int(t != 1) for t in range(period))
    east = (0,)*period
    seen, bits = {}, []
    while (here, east) not in seen:
        seen[here, east] = len(bits)
        bits.append(str(here[0]))
        west = tuple(here[(t+1) % period] ^ (here[t] | east[t]) for t in range(period))
        here, east = west, here
    cut = seen[here, east]
    return "".join(bits[:cut][::-1]), "".join(bits[cut:])


def board(period, data, right="0"):
    """data begins at site zero. The station is always site -1."""
    patch, left = wall(period)
    return Row(patch + data, -len(patch), left, right)


def line(copies, data, right="0"):
    if copies < 0:
        raise ValueError("negative count")
    return board(3, BLOCK*copies + data, right)


def rays(strobe, backend="auto"):
    """Replay a Bell upper strip directly from the unmodified pilot seed."""
    if strobe < 0:
        raise ValueError("negative strobe")
    t = P*strobe + 1
    _, (data,) = sample(BASE, [(t, t+10, 49)], backend)
    return data


def socket(strobe, right="0", backend="auto"):
    return board(4, "11001" + rays(strobe, backend), right)


def listen(row, through, backend="auto"):
    """Return the starting tick of the first 00, or None over this finite run."""
    if through < 0:
        raise ValueError("negative tick")
    name, values = sample(row, ((t, -1, 1) for t in range(through+1)), backend)
    hits = "".join(values).find("00")
    return name, hits if hits >= 0 else None


def replay(copies=40, through=1024, backend="auto"):
    if through < 54:
        raise ValueError("inspect through at least tick 54")
    name, sharp = listen(board(9, f"{34:06b}"[::-1]), through, backend)
    _, delayed = listen(line(copies, "00", "101101"), 30*copies+2, backend)
    direct = [listen(board(3, rays(s, backend)), through, backend)[1] for s in LABELS]
    guarded = [listen(socket(s, "010001", backend), through, backend)[1] for s in LABELS]
    if (sharp, delayed) != (10, 30*copies+1):
        raise AssertionError((sharp, delayed))
    if direct != [10, 10, 4, 7, 1] or guarded != [None]*4+[53]:
        raise AssertionError((direct, guarded))
    return name, sharp, delayed, direct, guarded


def dispatch(n, pair, tail="0"):
    """Feed the actual ray-nine NOR result to the Flare terminal at tick two."""
    if n < 1 or len(binary(pair)) != 2:
        raise ValueError("expected a positive distance and two input bits")
    terminal = 13*(n+1)
    left = "".join(bit(-71-i) for i in range(143))
    data = f"{0x300e6:018b}"[::-1] + pair
    return Row(data, terminal-17, left, tail)


def flight(n, pair, tail="0", backend="auto"):
    row = dispatch(n, pair, tail)
    terminal = 13*(n+1)
    due = 2 + 26*(n+1)
    windows = [(1, terminal+1, 1), (2, terminal-7, 8)]
    windows += [(t, -2, 4) for t in range(due+50)]
    name, reports = sample(row, sorted(windows), backend)
    pulse, plug = (s for s in reports if len(s) != 4)
    alarm = next((t for t, v in enumerate(s for s in reports if len(s) == 4)
                  if v == "0011"), None)
    on = pair == "00"
    if (pulse, plug, alarm) != (str(int(on)), "0000110"+str(int(not on)),
                                due if on else None):
        raise AssertionError((pulse, plug, alarm))
    return name, alarm


PROGRAM = Program(("10000", "00001", "", "", ""))
RAISED = f"{0xe87:012b}"[::-1]


def payload(data):
    return "".join("1"+b+"000" for b in binary(data))


def encode(data):
    """Only length and individual bits enter the compiler."""
    tiles = "".join(RAISED if b == "1" else BLOCK for b in binary(data))
    return Row(BLOCK*(len(data)+1)+tiles, 0, BLOCK[::-1], BLOCK)


def generated(data, backend="auto"):
    """Compare cyclic tag steps with the fixed 101 detector on an unedited orbit."""
    row = encode(data)
    # This horizon covers a mark or a complete return in this restricted family.
    steps = 10*len(data)+5
    name, reports = sample(row, ((t, -2, 3) for t in range(6*steps+2)), backend)
    alarm = next((t for t, r in enumerate(reports) if r == "101"), None)
    initial = payload(data)
    source = None
    for j, (phase, word) in enumerate(PROGRAM.states(initial, steps)):
        if phase == 4 and word.startswith("1"):
            if j < len(initial):
                raise AssertionError("unexpected mark on the initial tape")
            source = j
            break
        if j == len(initial) and word == initial:
            break
    else:
        raise AssertionError("expected a source mark or a complete return")
    if alarm != (6*source+1 if source is not None else None):
        raise AssertionError((data, source, alarm))
    return name, source, alarm


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--copies", type=int, default=40)
    parser.add_argument("--through", type=int, default=1024)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--word", default="000100")
    args = parser.parse_args()
    result = replay(args.copies, args.through, args.backend)
    print("runner", result[0])
    print("spacing nine", result[1])
    print("delay line", result[2])
    print("Bell labels", LABELS)
    print("direct, spacing three", result[3])
    print("spacer, spacing four", result[4])
    print("NOR flights", [flight(32, pair, backend=args.backend)[1]
                          for pair in ("11", "01", "10", "00")])
    print("source step and first 101", generated(args.word, args.backend)[1:])
