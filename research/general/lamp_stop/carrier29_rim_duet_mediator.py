"""A moving zero marker drives a second bank directly or through OR/NOR gates.

With no intervention all windows belong to one Rule 30 orbit. A diagnostic
edit can flip the marker's distinguishing bit, the high bit seven ticks later,
or the low operand at a single gate. The loader takes no computed branch.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_bridge as bridge
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

ADAPTER = "2022002".ljust(84, "0")
SIGNALS = ("1220021220121222020202012201212121222021",
           "2122202122121202020212221200121220121202")
# OR with zero, NOR with zero, NOR with one, OR with one.
WORDS = {c: p.ljust(88, "0") for c, p in zip(
    "IN01", ("20002002002", "20002022002", "30002022002", "30002002002"), strict=True)}
SWAP = dict(zip("IN01", "10NI", strict=True))
IDENTITY = Banks("1", "0")


class Decoder(NamedTuple):
    plate: str
    phase: int
    ticks: int


DIRECT = Decoder(bridge.q.pair.field("00011101111", 17), 21, 356)
FINAL = Decoder(bridge.q.pair.field("101111", 25), 26, 177)


class Report(NamedTuple):
    engine: str
    marker: str
    high: int
    commands: tuple[int, ...]
    selected: int
    next_high: int
    alarm_date: int | None
    hits: tuple[int, ...]


def action(op, bit):
    if op not in WORDS or bit not in (0, 1):
        raise ValueError("invalid gate")
    return int(bit or op in "01") ^ int(op in "N0")


def header(program):
    if program is None:
        return ""
    if not isinstance(program, str) or set(program)-WORDS.keys():
        raise ValueError("use instructions I N 0 1")
    return ADAPTER+"".join(WORDS[c] for c in program)


def line(word, payload, alarm=False):
    """Install pairs from west to east, preloading their common emitted trits."""
    while word:
        prefix = word.rstrip("0")
        n = len(word)-len(prefix)
        if n:
            payload = bridge._restore(payload, n, "0", alarm)+"00"*n
        if not prefix:
            break
        pair = int(prefix[-1])
        payload = bridge._restore(payload, 1, "0211"[pair], alarm)+f"{pair:02b}"
        word = prefix[:-1]
    return payload


def stages(n, program=None):
    age = len(header(program))
    code = DIRECT if program is None else FINAL
    s = bridge.Stage(6+488*16*n+bridge.q.base(1), 2+16*715*n+9717, n)
    edge = bridge.Stage(s.start+8+age, s.ray+11+2*age, 1)
    last = bridge.Stage(edge.start+code.ticks+632+22712+bridge.q.base(0),
                        edge.ray+len(code.plate)+914+31344+9717, 1)
    return s, edge, last


@lru_cache(maxsize=4)
def material(n, program=None, alarm=False):
    code = DIRECT if program is None else FINAL
    last = stages(n, program)[2]
    payload = bridge.dock.terminal(last.start+8).data if alarm else ""
    payload = bridge._sensor(payload, 0, alarm)
    payload = bridge._bank(IDENTITY, payload, alarm)
    payload = bridge._undo(payload, code.phase, code.ticks, alarm)+code.plate
    payload = line(header(program), payload, alarm)
    payload = bridge._sensor(payload, 1, alarm)
    return bridge._undo(payload, 23+5*16*n, 6+488*16*n, alarm)


def board(bits, program=None, *, alarm=False):
    src = bridge.q.counter.board(binary(bits)*16)
    patch = material(len(bits), program, alarm)
    if alarm:
        last = stages(len(bits), program)[2]
        return Row(patch+src.data, bridge.dock.limit(last.start+8), "01", src.right)
    return Row(patch+src.data, src.start-len(patch), "0", src.right)


def observe(bits, program=None, *, stamp=False, force=False, edit=None, alarm=False,
            backend="auto"):
    """Sample both decisions, every gate and the full common decoder history."""
    s, edge, last = stages(len(bits), program)
    if edit is not None and not 0 <= edit < len(program or ""):
        raise ValueError("expected a gate index")
    row = board(bits, program, alarm=alarm)
    code = DIRECT if program is None else FINAL
    width = len(code.plate)
    shift = bridge.dock.port(last.start+8)-last.window(8, -10, 1)[1] if alarm else 0
    date = bridge.dock.date(last.start+8) if alarm else None
    hits = [(t, bridge.dock.SITE-shift, len(bridge.dock.MARKER))
            for t in range(date-1, date+2)] if alarm else []
    windows = {s.window(1, -10, 11), s.window(8, -10, 1), edge.window(0, 1-width, width),
               last.window(8, -10, 1), *hits}
    history = [edge.window(j, 1-width, 2)
               for j in range(code.ticks+max(map(len, bridge.q.pair.MARK)))]
    windows.update(history)
    ports = []
    if program is not None:
        for i in range(len(program)+1):
            k = 84+88*i
            port = bridge.Stage(s.start+8+k, s.ray+11+2*k, 1)
            ports.append(port)
            windows.update(port.window(j, 1, 2) for j in range(40))
            if i < len(program):
                windows.update(port.window(j, -1, 2) for j in (0, 1))

    edits = []
    if stamp:
        edits.append(s.window(1, 0, 1))
    if force:
        edits.append(s.window(8, -10, 1))
    if edit is not None:
        edits.append(ports[edit].window(0, 0, 1))
    order = sorted(windows)
    engine, data = sample(row, [(t, x+shift, w) for t, x, w in order], backend,
                          flips=[(t, x+shift) for t, x, _ in edits])
    raw = dict(zip(order, data, strict=True))

    def trits(keys):
        return "".join(str(min(int(raw[key], 2), 2)) for key in keys)

    commands = []
    for i, port in enumerate(ports):
        value = SIGNALS.index(trits(port.window(j, 1, 2) for j in range(40)))
        commands.append(value)
        if i < len(program):
            pair = int(raw[port.window(0, -1, 2)], 2)
            if pair != int(WORDS[program[i]][0]):
                raise AssertionError(f"wrong operand at gate {i}")
            pair ^= i == edit
            if int(raw[port.window(1, -1, 2)], 2) != (3-pair if value else (pair+1) % 4):
                raise AssertionError(f"wrong arithmetic operation at gate {i}")

    if raw[edge.window(0, 1-width, width)] != code.plate:
        raise AssertionError("wrong decoder at contact")
    trace = trits(history)
    if trace[:code.ticks] != (bridge.q.rim.CLOCK*14)[code.phase:code.phase+code.ticks]:
        raise AssertionError("wrong decoder history")
    selected = int(trace[code.ticks] == "1")
    if not trace[code.ticks:].startswith(bridge.q.pair.MARK[selected]):
        raise AssertionError("wrong flag")
    return Report(engine, raw[s.window(1, -10, 11)], int(raw[s.window(8, -10, 1)]),
                  tuple(commands), selected, int(raw[last.window(8, -10, 1)]), date,
                  tuple(t for t, x, w in hits if raw[t, x, w] == bridge.dock.MARKER))


def check(report, bits, program=None, *, stamp=False, force=False, edit=None):
    live = int("1" in bits)
    if report.marker != f"{1209-live:011b}" or report.high != live ^ stamp:
        raise AssertionError("incorrect old marker or high bit")
    state = live ^ stamp ^ force
    if program is not None:
        expected = [state]
        for i, op in enumerate(program):
            state = action(SWAP[op] if i == edit else op, state)
            expected.append(state)
        if report.commands != tuple(expected):
            raise AssertionError("incorrect intermediate states")
    if report.selected != state or report.next_high != state:
        raise AssertionError("wrong bank or next register")
    if report.alarm_date is not None and report.hits != (() if state else (report.alarm_date,)):
        raise AssertionError("wrong detector history")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--program", help="gate string over I N 0 1, default uses direct plate")
    parser.add_argument("--stamp", action="store_true", help="toggle marker bit after sampling")
    parser.add_argument("--force", action="store_true", help="toggle high after sampling")
    parser.add_argument("--edit", type=int, help="toggle the low operand at the indicated gate")
    parser.add_argument("--alarm", action="store_true", help="attach stationary detector")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    opts = dict(stamp=args.stamp, force=args.force, edit=args.edit)
    report = observe(args.bits, args.program, alarm=args.alarm, backend=args.backend, **opts)
    check(report, args.bits, args.program, **opts)
    print(report)


if __name__ == "__main__":
    main()
