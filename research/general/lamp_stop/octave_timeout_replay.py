"""Run destructive timeout tests, recharges and a stationary Rule 30 alarm.

A stage starts with Z (zero and live) or P (positive). Subsequent letters
0/1 conditionally load a constant, A/B NAND the bit with 0/1. Each acting
job increments the new counter iff its incoming bit is zero. The short
replay stops at the final contact. --alarm includes the fixed detector.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_phase_fork as fork
from research.general.grid_revisit.grid_revisit_phase_alarm import Dock, chain
from research.general.lamp_stop.octave_timeout import WIDTH, cells, layers, pair
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse
from research.hidden_tile.turn.hidden_tile_turn import MARKER


def timing(initial, stages):
    if any(not stage or stage[0] not in "ZP" for stage in stages):
        raise ValueError("start each stage with Z or P")
    if any(set(job)-set("01AB") for job in (initial, *(s[1:] for s in stages))):
        raise ValueError("jobs are 0, 1, A or B")
    return 11826+10051*len(initial)+sum(871+10051*(len(s)-1) for s in stages)


def record(op, phase):
    if op == "A":
        tiles = ("upPass", "up", "adapter")
    elif op == "0":
        tiles = ("down", "downPass", "adapter")
    else:
        tiles = ("up", "upPass", "adapter")
    data = []
    for tile in tiles+("rest",)*7:
        _, width, shift, _ = fork.TILES[tile]
        data.append(f"{fork.layers(tile)[phase % 34]:0{width}b}")
        phase += shift
    result = "".join(data)[::-1]
    if len(result) != fork.WIDTH:
        raise AssertionError("wrong operand size")
    return result


def jobs(script, phase):
    parts = []
    for op in script:
        parts.append(f"{layers(1)[phase % 34]:0{WIDTH}b}"[::-1])
        phase += 13
        parts.append(record(op, phase))
    return "".join(reversed(parts))


def rewind(target, phase, ticks):
    clock = "".join(str(pair(phase+k)) for k in range(ticks))
    return _inverse(target, ticks, clock)


@lru_cache(maxsize=3)
def receiver(initial, stages, alarm):
    """West of the Fork source. No query, payload or bound supplied."""
    if not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin for multi-stage initialization")
    dock = Dock(timing(initial, stages), 18)
    target = chain(dock) if alarm else "10"
    j = dock.port
    for stage in reversed(stages):
        count = len(stage)-1
        ticks = 871+10051*count
        target = rewind(target, 31+13*count, ticks)
        target += jobs(stage[1:], 31)+f"{cells(stage[0]=='P'):0{WIDTH}b}"[::-1]
        j += WIDTH+13420*count-ticks
    ticks = 11826+10051*len(initial)
    target = rewind(target, 24+13*len(initial), ticks)+jobs(initial, 24)
    j += 13420*len(initial)-ticks
    start = j-len(target)
    if start % 2 or (alarm and start != -202-4*(dock.date-1)):
        raise AssertionError(("western alignment", start))
    return Row(target, start, "01", "0"), dock


def install(q, w, stages, *, initial="", alarm=False):
    west, dock = receiver(initial, tuple(stages), alarm)
    source = fork.install(q, w)
    return Row(west.data+source.data, west.start, west.left, source.right), dock


def _charge(bit, ops):
    count = 0
    for op in ops:
        count += 1-bit
        bit = int(op == "A" or (op in "1B" and not bit))
    return count, bit


@dataclass(frozen=True)
class Trace:
    engine: str
    contacts: tuple[int, ...]
    probes: tuple[tuple[int, int, int], ...]
    accept: bool
    deadline: int
    reports: tuple[int, ...] | None


def replay(q, w, stages, *, initial="", alarm=False, flip=None, backend="auto"):
    row, dock = install(q, w, stages, initial=initial, alarm=alarm)
    if not EXE.is_file() and backend != "python":
        raise RuntimeError("build orbit_fast for large timeouts")
    if flip is not None and not (0 <= flip < len(stages) and len(stages[flip]) > 1):
        raise ValueError("flip requires a stage with at least one job")
    t = 11826+10051*len(initial)
    j = dock.port+sum(323+3369*(len(s)-1) for s in stages)
    contacts, probes, edit = [], [], None
    for a, stage in enumerate(stages):
        contacts.append((t, j, 1))
        if len(stage) > 1:
            probes.append((t+1371, j-498, 1))
            if a == flip:
                edit = probes[-1][:2]
        t += 871+10051*(len(stage)-1)
        j -= 323+3369*(len(stage)-1)
    contacts.append((t, j, 1))
    if (t, j) != (dock.deadline, dock.port):
        raise AssertionError("wrong final contact")
    alarms = [(s, -194, len(MARKER)) for s in range(dock.date-1, dock.date+2)] if alarm else []
    windows = sorted(contacts+probes+alarms)
    engine, results = sample(row, windows, backend, flip=edit)
    raw = dict(zip(windows, results, strict=True))
    inputs = tuple(int(raw[x]) for x in contacts)
    pins = tuple((t, i, int(raw[t, i, 1])) for t, i, _ in probes)

    # Evaluate the specification only after recording all physical probes.
    address = q.find("1")
    if address == -1:
        count, bit = 1, 0
    else:
        count, bit = _charge(int(w[address]), initial)
        count += 270*address
    r = 0
    for a, stage in enumerate(stages):
        if inputs[a] != int(count != 0 or not bit):
            raise AssertionError(("contact", a, inputs[a], count, bit))
        bit = int(count > 0) if stage[0] == "P" else int(count == 0 and bit)
        if len(stage) > 1:
            if pins[r][2] != bit:
                raise AssertionError(("decision", a, pins[r], bit))
            r += 1
        count, bit = _charge(bit ^ (a == flip), stage[1:])
    accept = count == 0 and bit == 1
    if inputs[-1] != int(not accept):
        raise AssertionError(("terminal", inputs[-1], count, bit))
    reports = None
    if alarm:
        reports = tuple(s for s, i, n in alarms if raw[s, i, n] == MARKER)
        if reports != ((dock.date,) if accept else ()):
            raise AssertionError(("report", reports, accept))
    return Trace(engine, inputs, pins, accept, dock.deadline, reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("requests")
    parser.add_argument("payload")
    parser.add_argument("stages", nargs="*")
    parser.add_argument("--initial", default="")
    parser.add_argument("--flip", type=int)
    parser.add_argument("--alarm", action="store_true")
    a = parser.parse_args()
    print(replay(a.requests, a.payload, a.stages, initial=a.initial, alarm=a.alarm, flip=a.flip))
