"""A growing list of OR instructions with one-cell probes and a fixed alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit.grid_revisit_phase_alarm import Dock, west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_bridge as bridge
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.turn import hidden_tile_turn as turn


def commands(f, bits):
    if f not in (0, 1):
        raise ValueError("F must be binary")
    yield 1
    for bit in binary(bits):
        yield 1-int(bit)
        yield 1
    yield from (1, 1-f, f, 0, 0)
    for bit in bits:
        yield 1
        yield int(bit)
    yield 0


def install(a, b, c, f, bits, *, alarm=True):
    n = len(bits)
    dock = Dock(6622+3314*n, 94+52*n)
    site = dock.seam+8667+4419*n
    blocks = [f"{bridge.LINK:01193b}"[::-1]+bridge.station(a, b, c).data]
    for i, bit in enumerate(commands(f, bits)):
        p = phase.layers(bit)[(3+13*i) % 34]
        blocks.append(f"{p:0{phase.SPAN[bit]}b}"[::-1])
    data = "".join(reversed(blocks))
    if len(data) != site+44-dock.seam:
        raise AssertionError("wrong number of occupied command cells")
    if alarm:
        receiver = west(dock)
        row = Row(receiver+data, dock.seam-len(receiver), "01", "0")
    else:
        row = Row(data, dock.seam)
    return row, dock, site


def locations(site, bits):
    t, i = 1909, site-503
    yield t, i
    for bit in bits:
        t += 1538 if bit == "1" else 1776
        i -= 493 if bit == "1" else 612
        yield t, i


@dataclass(frozen=True)
class Report:
    engine: str
    source: tuple[int, int]
    taps: tuple[tuple[int, int, int, int], ...]
    input_bit: int
    date: int
    reports: tuple[int, ...] | None


def replay(a, b, c, f, bits, *, flip=None, alarm=True, backend="auto"):
    if flip is not None and flip not in range(len(bits)+1):
        raise ValueError("flip index outside the register")
    row, dock, site = install(a, b, c, f, bits, alarm=alarm)
    taps = list(locations(site, bits))
    source = [(155, site, 1), (375, site, 1)]
    windows = source.copy()
    for k, (t, i) in enumerate(taps):
        windows += [(t, i, 1), (t, i-(2073 if k == len(bits) else 879), 1)]
    d, j = dock.deadline, dock.port
    windows.append((d, j, 1))
    alarms = [(t, -194, len(turn.MARKER)) for t in range(dock.date-1, dock.date+2)]
    if alarm:
        windows += [(d+78, j-59, 1), *alarms]
    change = None if flip is None else taps[flip]
    engine, values = sample(row, windows, backend, flip=change)
    read = dict(zip(windows, values, strict=True))
    start = tuple(int(read[q]) for q in source)
    if start != (a | b, (a | b) & c):
        raise AssertionError(("controller", start))
    # The installation never evaluates the OR chain.
    state = 1-start[1]
    trace = []
    for k, (t, i) in enumerate(taps):
        last = k == len(bits)
        operand = int(read[t, i-(2073 if last else 879), 1])
        raw = int(read[t, i, 1])
        if raw != state or operand != (f if last else int(bits[k])):
            raise AssertionError(("tap", k, t, i, raw, operand))
        trace.append((t, i, raw, operand))
        state = (state ^ int(flip == k)) | (1-operand if last else operand)
    input_bit = int(read[d, j, 1])
    if input_bit != 1-state:
        raise AssertionError(("contact", input_bit, state))
    reports = None
    if alarm:
        reports = tuple(t for t, i, w in alarms if read[t, i, w] == turn.MARKER)
        if read[d+78, j-59, 1] != str(state) or reports != ((dock.date,) if state else ()):
            raise AssertionError(("receiver", reports, dock.date, state))
    return Report(engine, start, tuple(trace), input_bit, dock.date, reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in "abcf":
        parser.add_argument(name, type=int, choices=(0, 1))
    parser.add_argument("bits")
    parser.add_argument("--flip", type=int, help="diagnostic after a zero-based register visit")
    parser.add_argument("--short", action="store_true", help="stop at contact and omit the receiver")
    args = parser.parse_args()
    trial = replay(args.a, args.b, args.c, args.f, args.bits, flip=args.flip, alarm=not args.short)
    print(trial.engine, "diagnostic" if args.flip is not None else "ordinary orbit")
    print("source", *trial.source)
    for k, (t, i, raw, operand) in enumerate(trial.taps):
        op = "F" if k == len(args.bits) else "X"
        print("tick", t, "site", i, "state", raw, op, operand)
    print("contact bit", trial.input_bit)
    if trial.reports is not None:
        print("alarms within one tick of", trial.date, trial.reports)
