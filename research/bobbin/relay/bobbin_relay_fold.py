"""The literal two-input gate and all subsequent NANDs on one Rule 30 orbit.

The default layout ends on period-101 stock. The alternate --strips
layout isolates input choices geometrically and keeps circulating forever
on negative inputs. Both use the same 30-site initial packet.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay import (
    ANCHOR, EXE, HEAD, INVERSE_EXE, MARK, PERIOD, SENSOR, SPATIAL, START, STRIDE,
    VERTICAL, Row, binary, edge, gates, positions, sample,
)
from research.hidden_tile.holly_four_ring.hidden_tile_holly_four_ring import commands
from research.hidden_tile.holly_four_station.hidden_tile_holly_four_station import (
    OUTBOUND, compile_turn, permutation, tape,
)
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, PATCH, SEND, clock, load, preload, stock, word,
)
from research.hidden_tile.holly_serial.hidden_tile_holly_serial import WEST, terminal

RESTART = PERIOD-HEAD
PIN = (13, 2562)
LAST = RESTART + ANCHOR + 2*PERIOD


def turn(i: int) -> int:
    return RESTART+PERIOD*i


def cut(i: int) -> int:
    return edge(i)+HEAD


def program(data: str) -> str:
    return "NN" + "".join(("C" if b == "1" else "N")+"NN" for b in binary(data))


def schedule(n: int) -> tuple[tuple[int, int], ...]:
    """The same predetermined raw sample coordinates for all words of length n."""
    if n < 0:
        raise ValueError("negative input length")
    events = [(RESTART, 7)]
    for i in range(n):
        events.extend(((turn(3*i+2)+64233, 2446), (turn(3*i+3)+2, 6), (turn(3*i+4), 7)))
    events.append((turn(3*n+1)+1, 3))
    return tuple(events)


def _station(op: str, future: str, backend: str) -> str:
    """Prepend one stationary four-slot turn to an arbitrary western continuation."""
    target = load(compile_turn(op), future, backend)
    y = preload(target, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y+"0"*1280, backend)
    assert len(y) == PERIOD+len(future)
    return y


def _contact(future: str, backend: str) -> str:
    keys = commands("N")+OUTBOUND+permutation("afterN")
    y = load(keys, future, backend)
    assert len(y) == len(future)+2550+RESTART
    return y


@lru_cache(maxsize=4)
def _serial(data: str, full: bool, backend: str) -> str:
    ops = program(data)
    end = turn(len(ops))+ANCHOR
    left = -963+10*end-101*(end//5)
    # Fast path constructs exactly the suffix needed for all replay windows.
    width = -left+101 if full else end+len(VERTICAL)+202-SENSOR
    y = terminal(width-turn(len(ops)), backend)
    for op in reversed(ops):
        y = _station(op, y, backend)
    y = _contact(y, backend)
    assert len(y) == width+2550
    if full:
        assert y[:101] == WEST[::-1]
        y = y[101:]
    return y


@lru_cache(maxsize=4)
def _strips(data: str, backend: str) -> str:
    count = 1+len(data)
    result = bytearray(_contact(tape("N"*(3*count), backend), backend), "ascii")
    for k, d in enumerate(data, start=1):
        if d == "1":
            west = tape("N"*(3*k-1)+"C"+"N"*3, backend)
            selected = _contact(west, backend)
            left, right = cut(k+1)+1-2550, cut(k)+1-2550
            assert len(selected) >= -left
            result[left:right] = selected[left:right].encode("ascii")
    assert len(result) == 2550+RESTART+STRIDE*count
    return result.decode("ascii")


def encoder(bits: str, *, strips: bool = False, full: bool = False, backend: str = "auto") -> Row:
    """Only the leading operands enter the eastern packet, one site each."""
    if len(binary(bits)) < 2:
        raise ValueError("supply two leading bits, followed by any number of data bits")
    if full and strips:
        raise ValueError("full western reconstruction is available on period-101 stock")
    if backend == "auto" and not (EXE.is_file() and INVERSE_EXE.is_file()):
        raise RuntimeError("build orbit_fast and preload_fast")
    y = _strips(bits[2:], backend) if strips else _serial(bits[2:], full, backend)
    packet = 747322879 | (int(bits[0]) << 18) | (int(bits[1]) << 20)
    return Row(y+word(packet, 30), 2550-len(y), WEST if full else "0", "0")


@dataclass(frozen=True)
class Trace:
    backend: str
    head: int
    states: tuple[int, ...]
    gates: str
    reports: tuple[int, ...]
    column: tuple[int, ...] | None
    until: int
    diagnostic: bool


def replay(bits: str, *, strips: bool = False, full: bool = False, flip: bool = False,
           scan: bool = False, backend: str = "auto") -> Trace:
    """Take all samples on one orbit. Compare with the expected source only afterward."""
    row = encoder(bits, strips=strips, full=full, backend=backend)
    assert (row[2568], row[2570]) == tuple(map(int, bits[:2]))
    n = len(bits)-2
    end = LAST+STRIDE*n
    stop = end+len(VERTICAL)+202
    windows = [(t, x, 1) for t, x in (PIN, *schedule(n))]
    for i in range(3*n+3):
        t = turn(i)
        windows.extend(((t, 4, 4), (t+ANCHOR, START, len(SPATIAL))))
        if not scan:
            windows.append((t+MARK, SENSOR, 1))
    if scan:
        windows.extend((t, SENSOR, 1) for t in range(stop))
    windows.sort()
    assert min(j-t for t, j, _ in windows) >= row.start
    engine, values = sample(row, windows, backend, flip=PIN if flip else None)
    raw = {(t, x): v for (t, x, _), v in zip(windows, values) if x != SENSOR}
    column = "".join(v for (_, x, _), v in zip(windows, values) if x == SENSOR)
    head = int(raw[PIN])
    assert head == int(bits[0]) & int(bits[1])
    fired = head ^ flip
    expected = [str(1-fired)]
    codes = [2 if fired else 3, 4 if fired else 1, 4 if fired else 0]
    for d in map(int, bits[2:]):
        if fired and strips:
            break
        codes.append(4 if fired else (2 if d else 3))
        fired |= d
        expected.extend(map(str, (1-d, fired, 1-fired)))
        codes.extend((4 if fired else 1, 4 if fired else 0))
    if len(codes) == 3*n+3:
        expected.append(str(fired))
    cells = "".join(raw[point] for point in schedule(n)[:len(expected)])
    assert cells == "".join(expected), (cells, expected)
    states, reports = [], []
    for i, code in enumerate(codes):
        t = turn(i)
        state = raw[t, 4]
        states.append(int(state[0]+state[2]+state[3], 2))
        assert states[-1] == code, (t, code, states)
        pulse = column[t+MARK if scan else i]
        assert int(pulse) == (code != 4)
        panel = raw[t+ANCHOR, START] == SPATIAL
        assert panel == (code == 4)
        if panel:
            reports.append(t+ANCHOR)
    until = turn(len(codes)-1)+ANCHOR
    observed = None
    if scan:
        observed = tuple(positions(column[:until+len(VERTICAL)] if strips else column, VERTICAL))
        assert observed == tuple(reports), (observed, reports)
        if not strips:
            assert column[end+327:-101] == column[end+428:]
    return Trace(engine, head, tuple(states), cells, tuple(reports), observed, until, flip)


def source(bits: str, trace: Trace) -> int | None:
    """Separate compressed FIFO replay for short words. No source data enter the orbit."""
    from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool

    if trace.diagnostic:
        raise ValueError("the overridden head is not the original FIFO execution")
    inputs = tuple(map(int, bits))
    circuit = gates(len(bits)-2)
    pool = Pool()
    run = pool.execute(pool.compile(inputs, circuit), len(inputs)+len(circuit))
    highs = run.reports[len(inputs):len(inputs)+len(trace.gates)]
    assert tuple(h.phase for h in highs) == tuple(1+2*int(d) for d in trace.gates)
    assert (run.empty is not None) == bool(trace.reports)
    return run.empty


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="pq followed by the data word")
    parser.add_argument("--scan", action="store_true", help="check every vertical window")
    parser.add_argument("--full", action="store_true", help="verify the full western patch and one extra period")
    parser.add_argument("--strips", action="store_true", help="use separated western strips through the first hit")
    parser.add_argument("--flip", action="store_true", help="invert just the generated head at tick 13")
    parser.add_argument("--source", action="store_true", help="compare with FIFO (very short inputs only)")
    args = parser.parse_args()
    if args.source and args.flip:
        parser.error("diagnostic runs are distinct from the source execution")
    try:
        r = replay(args.bits, strips=args.strips, scan=args.scan, full=args.full, flip=args.flip)
    except (ValueError, RuntimeError) as e:
        parser.error(str(e))
    print("Backend", r.backend, "generated AND", r.head, "diagnostic flip", r.diagnostic)
    print("States", *r.states)
    print("NAND samples", r.gates)
    print("Sampled spatial reports through", r.until, r.reports)
    if args.scan:
        print("All vertical starts", r.column)
    if args.source:
        print("First empty FIFO command", source(args.bits, r))


if __name__ == "__main__":
    main()
