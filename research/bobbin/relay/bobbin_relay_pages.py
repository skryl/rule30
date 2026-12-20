"""One generated choice and two arbitrary equal-width five-rule continuations.

All tables are compiled from both continuations. Neither selector operand
enters the control region. Only the east packet sees them.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_fold import (
    ANCHOR, EXE, INVERSE_EXE, MARK, PERIOD, PIN, SENSOR, SPATIAL, START, VERTICAL, WEST,
    Row, _contact, binary, gates, positions, sample, terminal, turn, word,
)
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import turn as holly_turn

SWAP = tuple(i ^ 4 for i in range(8))
MERGE = tuple((i & 4) | 2 | int(i % 4 != 3) for i in range(8))
INVERT = tuple((i & 4) | (3 if i % 2 == 0 else 0) for i in range(8))
FINISH = tuple(0 if i & 2 else 4 for i in range(8))


def tables(left: str, right: str) -> tuple[tuple[int, ...], ...]:
    """Only one pair of literals enters each input-dependent table."""
    if len(binary(left)) < 2 or len(binary(right)) != len(left):
        raise ValueError("use equal-length pages with at least two bits each")
    cols = (left, right)
    enter, follow = [], []
    for i in range(8):
        r = 1-(i & 1)
        enter.append(4*r+2+int(cols[r][0]))
        r = i >> 2
        follow.append(4*r+(0 if i & 1 and cols[r][1] == "1" else 3))
    out = [tuple(enter), tuple(follow)]
    for j in range(2, len(left)):
        take = []
        for i in range(8):
            r = 1-(i >> 2)
            take.append(4*r+(i & 2)+1-int(cols[r][j]))
        out.extend((SWAP, tuple(take), MERGE, INVERT))
    return (*out, SWAP, FINISH)


def touch(k: int) -> tuple[int, int]:
    """Address pin after processing exactly k data letters."""
    if k < 0:
        raise ValueError("negative address index")
    return turn(4*k+2)+59462, 4653


def schedule(n: int) -> tuple[tuple[int, int], ...]:
    """Strictly ordered NAND samples from the continuation."""
    if n < 0:
        raise ValueError("negative data length")
    out = [(turn(2), 7)]
    for k in range(n):
        out.extend(((turn(4*k+4), 7), (turn(4*k+5), 7), (turn(4*k+6), 7)))
    out.append((turn(4*n+4), 4))
    return tuple(out)


@lru_cache(maxsize=4)
def _compile(left: str, right: str, full: bool, backend: str) -> str:
    ops = tables(left, right)
    end = turn(len(ops))+ANCHOR
    start = -963+10*end-101*(end//5)
    width = -start+101 if full else end+len(VERTICAL)+202-SENSOR
    y = terminal(width-turn(len(ops)), backend)
    for op in reversed(ops):
        y = holly_turn(op, y, backend)
    y = _contact(y, backend)
    assert len(y) == width+2550
    if full:
        assert y[:101] == WEST[::-1]
        y = y[101:]
    return y


def encoder(pair: str, left: str, right: str, *, full: bool = False, backend: str = "auto") -> Row:
    if len(binary(pair)) != 2:
        raise ValueError("expected two selector operands")
    tables(left, right)  # Validate before invoking any native tool.
    if backend == "auto" and not (EXE.is_file() and INVERSE_EXE.is_file()):
        raise RuntimeError("build orbit_fast and preload_fast")
    y = _compile(left, right, full, backend)
    bits = 747322879 | (int(pair[0]) << 18) | (int(pair[1]) << 20)
    return Row(y+word(bits, 30), 2550-len(y), WEST if full else "0", "0")


@dataclass(frozen=True)
class Trace:
    backend: str
    selector: int
    pins: tuple[int | None, ...]
    states: tuple[int, ...]
    gates: str
    reports: tuple[int, ...]
    vertical: tuple[int, ...] | None
    diagnostic: bool


def replay(pair: str, left: str, right: str, *, flip_head: bool = False,
           flip: int | None = None, scan: bool = False, full: bool = False,
           backend: str = "auto") -> Trace:
    """Measure one orbit, optionally overriding one site after its ordinary sample."""
    ops = tables(left, right)
    n = len(left)-2
    if flip is not None and (flip_head or flip not in range(n+1)):
        raise ValueError("select one diagnostic only, at gate 0 through the number of letters")
    row = encoder(pair, left, right, full=full, backend=backend)
    end = turn(len(ops))+ANCHOR
    stop = end+len(VERTICAL)+202
    windows = [(*PIN, 1)]+[(*touch(k), 1) for k in range(n+1)]
    for i in range(len(ops)+1):
        t = turn(i)
        windows.extend(((t, 0, 11), (t+ANCHOR, START, len(SPATIAL))))
        if not scan:
            windows.append((t+MARK, SENSOR, 1))
    if scan:
        windows.extend((t, SENSOR, 1) for t in range(stop))
    windows.sort()
    assert min(j-t for t, j, _ in windows) >= row.start
    edit = PIN if flip_head else (touch(flip) if flip is not None else None)
    name, values = sample(row, windows, backend, flip=edit)
    raw = {(t, j): v for (t, j, _), v in zip(windows, values) if j != SENSOR}
    column = "".join(v for (_, j, _), v in zip(windows, values) if j == SENSOR)
    head = int(raw[PIN])
    assert head == int(pair[0]) & int(pair[1])
    r = head ^ flip_head
    states = [2 if r else 3]
    reports, pins = [], []
    for i, op in enumerate(ops):
        state = states[-1]
        if op == SWAP and i % 4 == 2:
            k = (i-2)//4
            pending = state & 3 == 3
            if flip == k and not pending:
                raise ValueError("the selected address check has an already positive total")
            pin = int(raw[touch(k)]) if pending else None
            pins.append(pin)
            if pending:
                assert pin == 1-(state >> 2), (k, pin, state)
            if flip == k:
                state ^= 4
        states.append(op[state])
    for i, expected in enumerate(states):
        t = turn(i)
        panel = raw[t, 0]
        assert panel.startswith(packet(expected)), (i, expected, panel)
        pulse = column[t+MARK if scan else i]
        assert int(pulse) == (expected != 4)
        alarm = raw[t+ANCHOR, START] == SPATIAL
        assert alarm == (expected == 4)
        if alarm:
            reports.append(t+ANCHOR)
    physical = "".join(raw[t, 0][j] for t, j in schedule(n))
    page = (left, right)[r]
    total = int(page[0]) & int(page[1])
    expected = [str(1-total)]
    for k in range(n):
        if flip == k:
            page = (left, right)[1-r]
        d = int(page[2+k])
        total |= d
        expected.extend(map(str, (1-d, total, 1-total)))
    expected.append(str(total))
    assert physical == "".join(expected), (physical, expected)
    assert bool(reports) == bool(total)
    observed = None
    if scan:
        observed = tuple(positions(column, VERTICAL))
        assert observed == tuple(reports), (observed, reports)
        assert column[end+327:-101] == column[end+428:]
    return Trace(name, head, tuple(pins), tuple(states), physical, tuple(reports), observed, edit is not None)


def selected_source(left: str, right: str, trace: Trace) -> int | None:
    """Replay only the launched target. Lean proves the 24-sweep dispatcher alignment."""
    from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool

    if trace.diagnostic:
        raise ValueError("a diagnostic is a separate physical run")
    active = (left, right)[trace.selector]
    inputs = tuple(map(int, active))
    circuit = gates(len(active)-2)
    pool = Pool()
    run = pool.execute(pool.compile(inputs, circuit), len(inputs)+len(circuit))
    highs = run.reports[len(inputs):len(inputs)+len(trace.gates)]
    assert tuple(h.phase for h in highs) == tuple(1+2*int(d) for d in trace.gates)
    assert (run.empty is not None) == bool(trace.reports)
    return run.empty


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pair", help="two raw selector operands")
    parser.add_argument("left", help="first page, two operands then data")
    parser.add_argument("right", help="second page, equal length")
    parser.add_argument("--scan", action="store_true", help="check every vertical window")
    parser.add_argument("--full", action="store_true", help="verify one period beyond the full patch")
    parser.add_argument("--source", action="store_true", help="replay the launched FIFO for short pages")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--flip-head", action="store_true", help="invert just the generated AND at tick 13")
    group.add_argument("--flip", type=int, help="invert one pending address after this many data letters")
    args = parser.parse_args()
    if args.source and (args.flip_head or args.flip is not None):
        parser.error("diagnostic runs are distinct from the source")
    try:
        t = replay(args.pair, args.left, args.right, full=args.full, scan=args.scan,
                   flip_head=args.flip_head, flip=args.flip)
    except (ValueError, RuntimeError) as e:
        parser.error(str(e))
    print(t.backend, "generated AND", t.selector, "diagnostic", t.diagnostic)
    print("Register states", *t.states)
    print("Pending address pins", *("-" if p is None else p for p in t.pins))
    print("NAND samples", t.gates)
    print("Sampled spatial alarms", t.reports)
    if args.scan:
        print("All vertical alarms", t.vertical)
    if args.source:
        print("First empty command on launched FIFO", selected_source(args.left, args.right, t))


if __name__ == "__main__":
    main()
