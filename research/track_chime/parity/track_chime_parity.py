"""One parity flag per raw launch, then local auxiliary dividers and pulses."""
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from research.track_chime.flights.track_chime_flights import JOBS, compile_runner, fly, install, pack


def flags(stream):
    # A packed representation of the initially empty array of latches.
    occupied = 0
    for depth in stream:
        hit = 1 << depth
        yield (occupied & (hit-1)).bit_count() & 1
        occupied |= hit


@dataclass(frozen=True)
class Control:
    index: int
    odd: int
    hot: bool
    shadow: bool


@dataclass
class Cell:
    state: str = "idle"
    phase: int = 0
    control: Control | None = None
    first: int = 0


def run(rules, bits, ticks):
    """Sparse simulation. Tick zero is receipt of the very first flag.

    Each packet or message moves at most one site per tick. Site numbers
    increase to the west. Whole positions, timestamps and logs are for
    sparse storage and diagnostics. The input is only the bit iterator.
    """
    rates = tuple(pack(a) for a in rules)
    if not rates:
        raise ValueError("empty rule table")
    bits = iter(bits)
    cells = {}
    letters, reflections = [], []
    down, up = {}, {}
    slow = scout = chase = mirror = returner = None
    remaining = scout_phase = stride = 0
    first = Control(0, 0, False, False)
    for t in range(ticks):
        if t % 2 == 0:
            v = next(bits, None)
            if v is not None:
                down[0] = v, first
                first = None

        # Independent nearest-neighbor timer channels.
        if scout is not None:
            if not scout_phase:
                scout += 1
            scout_phase = (scout_phase+1) % 9
        if chase is not None:
            chase += 1
            if chase == scout:
                mirror = chase
                scout = chase = None
        if returner is not None:
            returner -= 1
            if returner in cells and cells[returner].state == "wait":
                cells[returner].state = "resume"
                reflections.append((t, returner))
                returner = None
        if slow is not None:
            remaining -= 1
            if not remaining:
                slow += 1
                remaining = stride
                if slow == mirror:
                    returner = slow
                    slow = mirror = None

        future, replies = {}, {}
        for site, pulse in up.items():
            if pulse == "stop" and site == 0:
                return letters, reflections, t
            cell = cells[site]
            if cell.state == "wait":
                if pulse == "second":
                    scout, scout_phase = site, 0
                elif pulse == "third":
                    chase = site
                else:
                    raise ArithmeticError("unexpected echo")
            else:
                replies[site-1] = pulse
                if pulse == "third":
                    # A provisional divider retires as the last echo passes.
                    cell.state = "idle"

        for site, (v, start) in down.items():
            cell = cells.setdefault(site, Cell())
            if start is not None:
                if cell.state != "idle":
                    raise ArithmeticError("station reused too early")
                cell.first = v
                cell.control = start
                cell.state = "second"
                continue
            if cell.state == "idle":
                continue
            if cell.state in ("pass", "wait"):
                cell.phase = (cell.phase+1) % 8
                if not cell.phase:
                    future[site+1] = v, None
                continue
            mode = cell.control
            if cell.state == "second":
                if v == mode.odd:
                    cell.state = "third"
                elif mode.shadow:
                    replies[site-1] = "second"
                    cell.state = "terminal"
                else:
                    letters.append((t, site, "E"))
                    if site == 0:
                        return letters, reflections, t
                    replies[site-1] = "stop"
                    cell.state = "idle"
                continue
            if cell.state == "terminal":
                cell.state = "idle"
                replies[site-1] = "third"
                continue
            if cell.state == "third":
                high = cell.first == mode.odd if mode.hot else v != mode.odd
                if not mode.shadow:
                    letters.append((t, site, str(int(high))))
                if high:
                    cell.state = "fourth"
                    continue
            elif cell.state == "fourth":
                cell.state = "fifth"
                continue
            elif cell.state not in ("fifth", "resume"):
                raise ArithmeticError("unknown divider state")
            write = cell.state == "fifth" and rates[mode.index] and not mode.shadow
            shadow = mode.shadow or bool(write)
            hot = mode.hot or cell.state == "resume"
            index = (mode.index+1) % len(rates) if not shadow else mode.index
            child = Control(index, mode.odd ^ 1, hot, shadow)
            future[site+1] = v, child
            cell.phase = 0
            if write:
                if any(x is not None for x in (slow, scout, chase, mirror, returner)):
                    raise ArithmeticError("timer collision")
                slow = site
                stride = remaining = 8*rates[mode.index]-1
                cell.state = "wait"
            else:
                cell.state = "pass"
        down, up = future, replies
    return letters, reflections, None


def replay(exe, launches=1 << 18, backend="auto"):
    name, streams = fly(exe, [install(w) for _, w in JOBS], launches, backend)
    return name, [run(rules, flags(row), 2*launches) for (rules, _), row in zip(JOBS, streams)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--launches", type=int, default=1 << 18)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"flights"
        compile_runner(exe)
        mode, rows = replay(exe, args.launches, args.backend)
        print(mode)
        for (rules, tape), (letters, returns, t) in zip(JOBS, rows):
            print(rules, tape, letters, returns,
                  "limit" if t is None else f"auxiliary output at {1+pack(tape)+t}")
