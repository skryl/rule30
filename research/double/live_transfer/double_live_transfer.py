"""Transfer X into Y and back in one Rule 30 orbit with five control taps."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.double.live.double_live import detector, seed
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class State(NamedTuple):
    pc: str
    x: int
    y: int

    def step(self):
        """Ordinary counter program, independent of the physical observer."""
        pc, x, y = self
        if pc == "drain":
            return State("addY", x-1, y) if x else State("back0", 0, y)
        if pc == "addY":
            return State("drain", x, y+1)
        if pc in ("back0", "back1"):
            if y:
                return State("addX"+pc[-1], x, y-1)
            return State("grow" if pc == "back1" else "stop", x, 0)
        if pc in ("addX0", "addX1"):
            return State("back1" if pc == "addX0" else "back0", x+1, y)
        if pc == "grow":
            return State("grow", x+1, y)
        if pc == "stop":
            return self
        raise ValueError("unknown instruction")


def _word(units, payload):
    if payload < 0 or payload.bit_length() > 64*units:
        raise ValueError("payload must fit strictly before the moving edge")
    return (1 << (64*units)) | payload


def install(x, y, payload=0):
    """Each unit adds fixed symbols. No test or outcome is encoded."""
    if min(x, y) < 0:
        raise ValueError("expected natural registers")
    b = "1"*x + "10" + "10"*x + "10"*y + "10"
    c = "11"*x + "1"*y + "111"
    return seed(b, c, _word(x+2*y, payload))


def homeward(x, y, payload=0):
    """Start the return loop two ticks before its next Y test."""
    if min(x, y) < 0:
        raise ValueError("expected natural registers")
    b = ("10"*(x+y+1))[x:]
    c = "1"*(y+1)
    return seed(b, c, _word(2+3*x+2*y, payload))


def control(row):
    """The four current cells in Two.Transfer.control."""
    a, b, c, d = (row[i] for i in (0, -66, -67, -95))
    if c:
        if b:
            return "drain" if d else "back1"
        return "back0" if d else "addX1"
    if b:
        return "grow" if a or d else "stop"
    return "addY" if d else "addX0"


def cue(row):
    """Return the next label and delay from the five sites alone."""
    pc = control(row)
    v = row[-121]
    if pc == "drain":
        return ("back0", 130) if v else ("addY", 1)
    if pc == "addY":
        return "drain", 63
    if pc in ("back0", "back1"):
        if bool(v) != (pc == "back1"):
            return "addX"+pc[-1], 1
        return ("grow" if pc == "back1" else "stop"), 57
    if pc in ("addX0", "addX1"):
        return ("back1" if pc == "addX0" else "back0"), 63
    return pc, 192 if pc == "grow" else 0


def decode(row, backend="auto"):
    """Read a checkpoint, using only the present finite snapshot.

    This function assumes a checkpoint. The five-site observer supplies
    checkpoint spacing. The rightmost one bounds the missing-bead search.
    """
    if "1" in row.right or "1" not in row.data:
        raise ValueError("expected a finite moving edge")
    edge = row.start + row.data.rindex("1")
    if edge < 1:
        raise ValueError("expected a positive moving edge")
    units = edge//64
    pc = control(row)
    if pc in ("stop", "grow"):
        return State(pc, (units-2)//3, 0)
    delay = 184 if pc.startswith("add") else 121
    k = units
    if units:
        # Free.cropped allows an arbitrary exterior beyond these cells.
        cropped = Row(cone(row, -edge-120, edge+1), -edge-120)
        windows = [(64*n+delay, 0, 1) for n in range(units)]
        _, bits = sample(cropped, windows, backend)
        if "1" in bits:
            k = bits.index("1")
    if pc in ("drain", "addY"):
        return State(pc, k, (units-k-(pc == "addY"))//2)
    return State(pc, (units-2-2*k-2*pc.startswith("add"))//3, k)


class Visit(NamedTuple):
    tick: int
    pc: str
    sensor: int
    successor: str
    delay: int


def replay(row, ticks, backend="auto"):
    """Follow an orbit without input values, a past label or a source model.

    The initial row must be a checkpoint. A separate, continuously
    monitored word checks the unique halt tick, including between visits.
    """
    if ticks < 0:
        raise ValueError("negative time")
    windows = [(t, -121, 124) for t in range(ticks+1)]
    _, trace = sample(row, windows, backend)
    due = 0
    visits = []
    alarm = detector(False)
    for t, cells in enumerate(trace):
        stop = False
        if t == due:
            here = Row(cells, -121)
            pc = control(here)
            successor, delay = cue(here)
            if visits and visits[-1].successor != pc:
                raise AssertionError(("successor", t, visits[-1], pc))
            visits.append(Visit(t, pc, here[-121], successor, delay))
            stop = pc == "stop"
            due = t+delay
        if (cells[-67:] == alarm) != stop:
            raise AssertionError(("detector", t, stop))
    return visits


def snapshots(row, visits, backend="auto"):
    """Decode independent finite snapshots at the observer's visit times."""
    if not visits:
        return []
    if "1" in row.right or "1" not in row.data:
        raise ValueError("expected a finite moving edge")
    initial = row.start + row.data.rindex("1")
    windows = [(v.tick, -r-120, 2*r+121) for v in visits for r in [initial+v.tick]]
    _, raw = sample(row, windows, backend)
    return [decode(Row(bits, start), backend) for bits, (_, start, _) in zip(raw, windows)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--ticks", type=int, default=1024)
    parser.add_argument("--payload", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if min(args.x, args.y, args.ticks, args.payload) < 0:
        parser.error("expected natural inputs")
    row = install(args.x, args.y, args.payload)
    visits = replay(row, args.ticks, args.backend)
    states = snapshots(row, visits, args.backend)
    print("   Tick  Label      X      Y    -121  Next      Delay")
    for v, state in zip(visits, states):
        print(f"{v.tick:7}  {v.pc:6} {state.x:5} {state.y:6} {v.sensor:7}  "
              f"{v.successor:7} {v.delay:6}")


if __name__ == "__main__":
    main()
