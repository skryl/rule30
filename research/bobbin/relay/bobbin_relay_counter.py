"""Table-specialized bounded CM2 with a live previous-decrement bit.

The layout generator receives the instruction table, entry label and depth.
Operand data enter only as unary threshold answers. An optional one-site
override happens in flight on a separate diagnostic orbit.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay import (
    ANCHOR, EXE, INVERSE_EXE, MARK, PERIOD, SENSOR, SPATIAL, START, VERTICAL,
    packet, positions, sample,
)
from research.bobbin.relay.bobbin_relay_pages import SWAP
from research.double.live_grid.double_live_grid import Instruction, State
from research.double.live_paths.double_live_paths import flag, read, shift
from research.hidden_tile.holly_serial.hidden_tile_holly_serial import _assemble

# Normalized CM2.example3 and Counter.Delay.table with out-of-range HALT labels.
BRANCH = (Instruction("decX", 3, 1), Instruction("incX", 2),
          Instruction("decX", 0, 3), Instruction("halt"))
DRAIN = (Instruction("decY", 0, 1), Instruction("decX", 4, 2),
         Instruction("incX", 3), Instruction("decX", 1, 4), Instruction("halt"))
RESET = tuple(3 if i == 4 else i for i in range(8))
INTAKE = tuple(int(i < 4) for i in range(8))
RELEASE = tuple(4 if i == 6 else 7 if i == 3 else 3 for i in range(8))
PIN = 4653


@dataclass(frozen=True)
class Literal:
    request: int
    atom: tuple

    def table(self, x: int, y: int) -> tuple[int, ...]:
        answer = read((), x, y, self.atom)
        return tuple(self.request if i == 5 and not answer else i for i in range(8))


@dataclass(frozen=True)
class Trial:
    path: tuple
    need: int
    checks: tuple
    turn: int


@dataclass(frozen=True)
class Stage:
    start: int
    trials: tuple[Trial, ...]
    end: int

    @property
    def touch(self) -> tuple[int, int]:
        return PERIOD*(self.start+1)+59462, PIN

    @property
    def date(self) -> int:
        return PERIOD*self.end+ANCHOR


@dataclass(frozen=True)
class Script:
    ops: tuple
    stages: tuple[Stage, ...]

    def tables(self, x: int, y: int) -> tuple:
        if not min(x, y) >= 0:
            raise ValueError("negative register")
        return tuple(op.table(x, y) if isinstance(op, Literal) else op for op in self.ops)

    def states(self, x: int, y: int, flip: int | None = None) -> tuple[int, ...]:
        if flip is not None and flip not in range(len(self.stages)):
            raise ValueError("select one installed stage")
        switch = None if flip is None else self.stages[flip].start+1
        out = [3]
        for k, op in enumerate(self.tables(x, y)):
            out.append(op[out[-1] ^ (4 if k == switch else 0)])
        return tuple(out)


def _choices(table, pc):
    """Enumerate every syntactically allowed exit in the order of Paths.moves."""
    kind, nz, zero = table[pc]
    if kind == "halt":
        return (("wait", pc),)
    if kind in ("incX", "incY"):
        return ((kind, nz),)
    if kind in ("decX", "decY"):
        return ((kind, nz), ("zero"+kind[-1], zero))
    raise ValueError("invalid instruction")


def _extrema(checks):
    """The four strongest thresholds, dropping constants. None means infeasible."""
    result = []
    for axis in ("first", "second"):
        lower = min((a[1] for a in checks if a[0] == axis and a[2]), default=None)
        upper = max((a[1] for a in checks if a[0] == axis and not a[2]), default=None)
        least = 0 if lower is None else max(0, 1-lower)
        if upper is not None and least+upper > 0:
            return None
        if lower is not None:
            result.append((axis, lower, True))
        if upper is not None:
            result.append((axis, upper, False))
    return tuple(result)


def _debit(edge):
    return int(edge[0] in ("decX", "decY"))


def compile_table(table: tuple, pc: int, h: int) -> Script:
    """Specialize by table alone. No initial operands, path oracle or halting query."""
    if h < 0 or not 0 <= pc < len(table):
        raise ValueError("invalid horizon or entry label")
    for q in range(len(table)):
        if any(dest not in range(len(table)) for _, dest in _choices(table, q)):
            raise ValueError("invalid destination")
    live = [((), (pc, 0, 0), ())]
    ops, stages = [], []
    for j in range(h+1):
        start = len(ops)
        ops.extend((RESET, SWAP, INTAKE))
        trials, children = [], []
        for path, place, tests in live:
            for edge in _choices(table, place[0]):
                route = path+(edge,)
                checks = tests+(flag(place, edge[0]),)
                if _extrema(checks) is None:
                    continue
                children.append((route, shift(place, edge), checks))
                # Deliberately remove the preceding flag before taking extrema.
                strip = _extrema(checks[:-2]+checks[-1:])
                assert strip is not None
                need = _debit(path[-1]) if j else 0
                won = 6 if edge[0] == "wait" else 2+_debit(edge)
                ops.append(tuple(5 if i == need else i for i in range(8)))
                ops.extend(Literal(need, check) for check in strip)
                trials.append(Trial(route, need, strip, len(ops)))
                ops.append(tuple(won if i == 5 else i for i in range(8)))
        live = children
        ops.append(RELEASE)
        stages.append(Stage(start, tuple(trials), len(ops)))
    return Script(tuple(ops), tuple(stages))


def checked(script: Script, table: tuple, s: State, states: tuple[int, ...]) -> tuple:
    """Independent comparison of measured packet states with the source run."""
    trace = []
    path = ()
    place = (s.pc, 0, 0)
    x, y = s.x, s.y
    for stage in script.stages:
        trace.append(s)
        assert (place[0], x+place[1], y+place[2]) == s
        edges = _choices(table, s.pc)
        op = table[s.pc].kind
        zero = (op == "decX" and not s.x) or (op == "decY" and not s.y)
        edge = edges[int(zero)]
        path += (edge,)
        winners = [a.path for a in stage.trials if states[a.turn] & 5 == 5]
        assert winners == [path], (winners, path)
        assert states[stage.end] == (4 if op == "halt" else 3+4*_debit(edge))
        place = shift(place, edge)
        s = s.step(table)
    return tuple(trace)


@dataclass(frozen=True)
class Replay:
    backend: str
    states: tuple[int, ...]
    pins: tuple[int, ...]
    reports: tuple[int, ...]
    vertical: tuple[int, ...] | None
    source: tuple[State, ...] | None


def replay(table: tuple, s: State, h: int, *, flip: int | None = None,
           scan: bool = False, full: bool = False, backend: str = "auto") -> Replay:
    """Run Rule 30 directly. The default materializes only the exact observation cone."""
    if backend == "auto" and not (EXE.is_file() and INVERSE_EXE.is_file()):
        raise RuntimeError("build orbit_fast and preload_fast")
    script = compile_table(table, s.pc, h)
    ops = script.tables(s.x, s.y)
    expected = script.states(s.x, s.y, flip)
    stop = script.stages[-1].date+len(VERTICAL)+202
    row = _assemble(ops, 3, backend, cone=None if full else stop-SENSOR)
    windows = [(*stage.touch, 1) for stage in script.stages]
    for k in range(len(ops)+1):
        tick = PERIOD*k
        windows.extend(((tick, 0, 11), (tick+ANCHOR, START, len(SPATIAL))))
        if not scan:
            windows.append((tick+MARK, SENSOR, 1))
    if scan:
        windows.extend((tick, SENSOR, 1) for tick in range(stop))
    windows.sort()
    assert min(j-t for t, j, _ in windows) >= row.start
    edit = None if flip is None else script.stages[flip].touch
    name, values = sample(row, windows, backend, flip=edit)
    raw = {(t, j): v for (t, j, _), v in zip(windows, values) if j != SENSOR}
    column = "".join(v for (_, j, _), v in zip(windows, values) if j == SENSOR)
    reports, states, pins = [], [], []
    for k, want in enumerate(expected):
        tick = PERIOD*k
        cells = raw[tick, 0]
        assert cells.startswith(packet(want)), (k, cells, want)
        states.append(int(cells[4]+cells[6]+cells[7], 2))
        pulse = column[tick+MARK if scan else k]
        assert int(pulse) == (want != 4)
        found = raw[tick+ANCHOR, START] == SPATIAL
        assert found == (want == 4)
        if found:
            reports.append(tick+ANCHOR)
    for stage in script.stages:
        bit = int(raw[stage.touch])
        assert bit == 1-(states[stage.start+1] >> 2)
        pins.append(bit)
    vertical = None
    if scan:
        vertical = tuple(positions(column, VERTICAL))
        assert vertical == tuple(reports)
        end = script.stages[-1].date
        assert column[end+327:-101] == column[end+428:]
    source = None if flip is not None else checked(script, table, s, tuple(states))
    return Replay(name, tuple(states), tuple(pins), tuple(reports), vertical, source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", choices=("branch", "drain"))
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("horizon", type=int)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--physical", action="store_true")
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    table = DRAIN if args.program == "drain" else BRANCH
    s = State(0, args.x, args.y)
    program = compile_table(table, s.pc, args.horizon)
    states = program.states(s.x, s.y, args.flip)
    if args.flip is None:
        checked(program, table, s, states)
    print(f"{len(program.ops)} turns, last release tick {program.stages[-1].date}")
    for j, stage in enumerate(program.stages):
        hits = [a.path for a in stage.trials if states[a.turn] == 5]
        print(f"stage {j}, pin at {stage.touch[0]}, release {stage.date}, "
              f"packet {states[stage.end]}, path {hits}")
    if args.physical or args.scan or args.full:
        r = replay(table, s, args.horizon, scan=args.scan, flip=args.flip, full=args.full)
        print(f"Rule 30 {r.backend}, pins {r.pins}, reports {r.reports}, vertical {r.vertical}")
    else:
        print("Map-level check only. Add --physical for direct Rule 30 evolution.")


if __name__ == "__main__":
    main()
