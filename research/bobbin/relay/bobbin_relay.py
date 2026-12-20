"""Replay independent five-rule input strips on one stationary four-slot return.

The installer never tests the prefix. It uses one template per written
strip, then the native runner evolves one light cone. Optional diagnostics
change just the returning head after observing its ordinary value.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.bobbin.lanes.bobbin_lanes import pole
from research.bobbin.station_array.bobbin_station_array import gates
from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_four_station.hidden_tile_holly_four_station import (
    PERIOD, PIN, tape,
)
from research.hidden_tile.holly_six.hidden_tile_holly_six import (
    ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions,
)

STRIDE = 3*PERIOD
FIRST = 2*PERIOD + ANCHOR
HEAD = 64012


def edge(i: int) -> int:
    """Easternmost site in literal strip i."""
    return pole(3*i)


def install(word: str, count: int, backend: str = "auto") -> Row:
    """Construct the exact prefix needed for count trials, including two reports.

    Beyond the finite replay cone, the mathematical row continues on the
    silent deck and eventually becomes periodic. The Row object uses zeros
    outside the prefix. Those cells cannot reach the inspected sites in time.
    """
    binary(word)
    if count <= 0:
        raise ValueError("supply a positive trial count")
    if backend == "auto" and not (EXE.is_file() and INVERSE_EXE.is_file()):
        raise RuntimeError("build orbit_fast and preload_fast")
    n = 3*count+1
    field = bytearray(tape("N"*n, backend), "ascii")
    for i, bit in enumerate(word[:count]):
        if bit == "1":
            source = tape("N"*(3*i)+"C"+"N"*3, backend)
            left, right = edge(i+1)+1, edge(i)+1
            assert len(source) >= -left
            field[left:right] = source[left:right].encode("ascii")
    assert len(field) == PERIOD*n
    return Row(field.decode("ascii")+packet(0), -len(field))


@dataclass(frozen=True)
class Trial:
    index: int
    head: int
    command: int
    written: int
    gates: str
    pulses: str


@dataclass(frozen=True)
class Trace:
    backend: str
    trials: tuple[Trial, ...]
    reports: tuple[int, ...]
    until: int
    vertical: tuple[int, ...] | None


def replay(word: str, *, count: int | None = None, flip: int | None = None,
           scan: bool = False, backend: str = "auto") -> Trace:
    """Measure raw cells. Optionally inspect every vertical window through the second report."""
    if count is None:
        count = max(1, len(word))
    row = install(word, count, backend)
    values = word[:count].ljust(count, "0")
    if flip is not None and (not 0 <= flip < count or "1" in values[:flip]):
        raise ValueError("only an active trial can be tested")
    end = STRIDE*count+ANCHOR
    until = end + len(VERTICAL)-1
    windows = []
    for i in range(count):
        t = STRIDE*i
        windows.extend(((t+HEAD, PIN, 1), (t+64233, 2446, 1),
                        (t+65312, 1966, 1), (t+65416, 1918, 1),
                        (t+PERIOD, 5, 3), (t+2*PERIOD, 4, 4)))
    for k in range(3*count+1):
        windows.extend(((k*PERIOD+ANCHOR, START, len(SPATIAL)), (k*PERIOD+MARK, SENSOR, 1)))
    if scan:
        windows.extend((t, SENSOR, 1) for t in range(until+1) if t % PERIOD != MARK)
    windows.sort()
    assert min(j-t for t, j, _ in windows) >= row.start
    edit = None if flip is None else (STRIDE*flip+HEAD, PIN)
    engine, signals = sample(row, windows, backend, flip=edit)
    raw = {(t, j): v for (t, j, _), v in zip(windows, signals)}
    trials, reports = [], []
    for i, bit in enumerate(values):
        t = STRIDE*i
        a = int(raw[t+HEAD, PIN])
        b = 1-int(raw[t+64233, 2446])
        admitted = 1-int(raw[t+65312, 1966] if b else raw[t+65416, 1918])
        first, second = raw[t+PERIOD, 5], raw[t+2*PERIOD, 4]
        gate_bits = raw[t+64233, 2446]+first[0]+second[3]
        pulses = "".join(raw[t+k*PERIOD+MARK, SENSOR] for k in range(4))
        trial = Trial(i, a, b, admitted, gate_bits, pulses)
        trials.append(trial)
        fire = b ^ (i == flip)
        assert (a, b) == (0, int(bit)), trial
        assert first[2] == second[3] == str(1-fire) == str(admitted), trial
        assert first[0] == second[0] == str(fire), trial
        assert pulses == ("1100" if fire else "1111"), trial
        if fire:
            reports = [t+FIRST, t+FIRST+PERIOD]
            break
        if i == flip:  # This comparison only certifies the two responses to this probe.
            break
    last = STRIDE*trials[-1].index + FIRST + PERIOD
    observed = [u for u in range(ANCHOR, last+1, PERIOD) if raw[u, START] == SPATIAL]
    if observed != reports:
        raise AssertionError(("spatial", observed, reports))
    vertical = None
    if scan:
        column = "".join(raw[t, SENSOR] for t in range(last+len(VERTICAL)))
        vertical = tuple(positions(column, VERTICAL))
        if vertical != tuple(reports):
            raise AssertionError(("vertical", vertical, reports))
    return Trace(engine, tuple(trials), tuple(reports), last, vertical)


def source(word: str, trace: Trace) -> int | None:
    """Run the compressed five-rule NAND compiler separately, for short words."""
    from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool

    inputs = (0, 0)+tuple(map(int, binary(word)))
    circuit = gates(len(word))
    pool = Pool()
    run = pool.execute(pool.compile(inputs, circuit), len(inputs)+len(circuit))
    for trial in trace.trials[:len(word)]:
        start = len(inputs)+1+3*trial.index
        assert tuple(v.phase for v in run.reports[start:start+3]) == tuple(
            1+2*int(bit) for bit in trial.gates)
    return run.empty


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--count", type=int, help="finite replay length in trials")
    parser.add_argument("--scan", action="store_true", help="check every vertical window")
    parser.add_argument("--flip", type=int, help="invert the returning head on a separate run")
    parser.add_argument("--source", action="store_true", help="run the source too, for very short inputs")
    args = parser.parse_args()
    if args.source and args.flip is not None:
        parser.error("a physical diagnostic is not an alternative FIFO execution")
    try:
        result = replay(args.word, count=args.count, flip=args.flip, scan=args.scan)
    except (ValueError, RuntimeError) as e:
        parser.error(str(e))
    print("Backend", result.backend)
    print("trial  head before test  command  admission  gate sites  pulses")
    for r in result.trials:
        print(f"{r.index:5}  {r.head:16}  {r.command:7}  {r.written:9}  {r.gates:>10}  {r.pulses:>6}")
    print("Sampled spatial reports through tick", result.until, result.reports)
    if args.scan:
        print("All vertical starts through tick", result.until, result.vertical)
    if args.source:
        print("First empty FIFO command", source(args.word, result))


if __name__ == "__main__":
    main()
