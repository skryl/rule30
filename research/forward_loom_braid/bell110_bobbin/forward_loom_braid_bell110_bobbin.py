"""Replay the 21-site Bobbin header and stationary Ladder alarms on one cone."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import TABLE, code, lag, load, scan, send
from research.forward_loom_braid.bell110_east.forward_loom_braid_bell110_east import ARRIVAL, PERIOD
from research.forward_loom_braid.bell110_ladder.forward_loom_braid_bell110_ladder import board, replay as ladder
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary
from research.watch_head_canal.needle.watch_head_canal_needle import age

HEADER = "".join(TABLE)
STEP = 256


def field(w):
    return load(code(binary(w)))+HEADER


def unpack(east):
    """Recover the program location and initial tape from physical bits alone."""
    x = binary(east)
    marks = [i for i in range(3, len(x), 5) if x[i] == "1"]
    if len(marks) != 1 or marks[0] < 8:
        raise ValueError("missing or ambiguous header")
    d = marks[0]-7
    if x[d:d+21] != HEADER or "1" in x[d+21:]:
        raise ValueError("unexpected program")
    return x[:d], d


def mirror(m):
    """Literal records witnessing the ambiguity of the unframed encoding."""
    if m < 0:
        raise ValueError("expected a nonnegative padding count")
    tape = HEADER+"0"*(1+5*m)
    p = scan(0, tape)
    if send(*send(*p)) != (4, (4, 1, 2, 4, 1)):
        raise AssertionError("incorrect FIFO state")
    return tape


@dataclass(frozen=True)
class Reading:
    backend: str
    header: int
    lag_commands: int
    windows: tuple[str, ...]
    alarm: int | None
    starts_checked: int


def replay(w, samples=2, backend="auto"):
    """Check the moving header and compare all active alarm windows.

    This is a finite Rule 30 replay. The Lean reader verifies entire
    source runs symbolically, with no bound on the number of commands.
    """
    x = field(w)
    r = board(samples, x, backend)
    raw = sample(r, [(0, 0, len(x))], backend)[1][0]
    tape, d = unpack(raw)
    if tape != load(code(w)) or int(HEADER[::-1], 2) != 0xc0881:
        raise AssertionError("bad initial data")
    ticks = range(0, PERIOD*samples+1, STEP)
    qs = [(t, d+t, 21) for t in ticks]
    qs.extend((PERIOD*k+ARRIVAL, 8, 6) for k in range(samples))
    qs.sort()
    engine, words = sample(r, qs, backend)
    obs = dict(zip(qs, words))
    if any(obs[t, d+t, 21] != HEADER for t in ticks):
        raise AssertionError("moving program changed")
    panel = ladder(samples, x, backend)
    seen = tuple(obs[k*PERIOD+ARRIVAL, 8, 6] for k in range(len(panel.seen)))
    if tuple(s[:5] for s in seen) != panel.seen:
        raise AssertionError("inconsistent gate sample")
    return Reading(engine, d, lag(w), seen, panel.first, panel.starts_checked)


def dates(w, steps):
    """Source schedule only. Each line gives command, physical tick and queue."""
    tape, d = unpack(field(w))
    e = age(0, tape)
    lengths = (5, 5, 5, 1, 5)
    program = field(w)[d:]
    for k in range(steps+1):
        yield k, STEP*(age(k, tape)-e), tape
        if not tape:
            return
        phase = k % len(lengths)
        j = sum(lengths[:phase])
        output = program[j:j+lengths[phase]] if tape[0] == "1" else ""
        tape = tape[1:]+output


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("tape")
    p.add_argument("--samples", type=int, default=2)
    p.add_argument("--dates", type=int, help="also show symbolically derived source dates")
    args = p.parse_args()
    if args.samples < 1 or (args.dates is not None and args.dates < 0):
        p.error("positive sample count and nonnegative command count required")
    print(replay(args.tape, args.samples))
    if args.dates is not None:
        print("Source calendar in ordinary ticks")
        for k, t, v in dates(args.tape, args.dates):
            print(k, t, v or "empty")


if __name__ == "__main__":
    main()
