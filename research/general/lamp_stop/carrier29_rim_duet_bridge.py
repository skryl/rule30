"""A Duet pair starts another paired command bank on the same Rule 30 run."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import borrow_dock as dock
from research.general.lamp_stop import carrier29_rim_duet as duet
from research.general.lamp_stop import carrier29_rim_quarter as q
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.restart.hidden_tile_restart import _inverse

PLATE = q.pair.field("01111", 25)
LEAD = 148
SEED = duet.State(1, 1)


class Stage(NamedTuple):
    start: int
    ray: int
    bound: int

    def window(self, age, offset, width):
        t = self.start+age
        return t, t-self.ray+offset, width


class Record(NamedTuple):
    rounds: tuple[duet.State, ...]
    high: int
    selected: int | None
    terminal: duet.State


class Report(NamedTuple):
    engine: str
    registers: tuple[Record, ...]
    alarm_date: int | None
    hits: tuple[int, ...]


def schedule(size, program):
    """All dates and positions depend only on lengths."""
    t, n = 6+488*16*size, q.counter.port(16*size)
    d, bound = 1, size
    for banks in program:
        width = len(banks.pairs())
        yield Stage(t+q.base(d), n+9717, bound)
        n += 10841+31344*width
        t += q.base(d)+788+22712*width
        d, bound = 0, width
    yield Stage(t+q.base(d), n+9717, bound)


def _restore(payload, ticks, pairs, alarm):
    # With a dock, retain the entire protected inverse checkerboard margin.
    if not ticks:
        return payload
    if alarm:
        # hidden_tile_pin expects a full boundary for this 29-tick clock.
        clock = (pairs*((ticks+len(pairs)-1)//len(pairs)))[:ticks]
        return _inverse(payload, ticks, clock)
    return preload(payload, ticks, pairs, "auto")


def _undo(payload, phase, ticks, alarm):
    return _restore(payload, ticks, duet._clock(q.reg.drive(phase, 29), 29), alarm)


def _bank(banks, payload, alarm):
    """Return.body with eight copies, independently of the selected branch."""
    commands = Banks(banks.positive*8, banks.zero*8)
    width = len(commands.pairs())
    payload = _undo(payload, 0, 29*width, alarm)
    payload = _undo(payload, 5, 488, alarm)+q.counter.slot(1, 0)
    for x, y in reversed(commands.pairs()):
        for bit in (y, x):
            payload = _undo(payload, 5, 488, alarm)+q.counter.slot(int(bit), 0)
    payload = _undo(payload, 22*width+1, 1834*width+144, alarm)
    return payload+q.pair.field(commands.lines()+q.pair.RELEASE, 0)


def _sensor(payload, d, alarm):
    payload = _restore(payload, 8, "21102121", alarm)+duet._word(SEED)
    payload = _restore(payload, q.base(d), duet._clock(q.idle(d), q.base(d)), alarm)
    return payload+q.phase(d)+q.driver()


@lru_cache(maxsize=4)
def _patch(size, program, alarm):
    last = tuple(schedule(size, program))[-1]
    payload = dock.terminal(last.start+8).data if alarm else ""
    payload = _sensor(payload, int(not program), alarm)
    for i in reversed(range(len(program))):
        payload = _bank(program[i], payload, alarm)
        payload = _undo(payload, 26, LEAD, alarm)+PLATE
        payload = _sensor(payload, int(i == 0), alarm)
    return _undo(payload, 23+5*16*size, 6+488*16*size, alarm)


def board(bits, program, *, alarm=False):
    """Both operands enter the board. Neither the tally nor the sign enters the loader."""
    program = tuple(program)
    src = q.counter.board(binary(bits)*16)
    patch = _patch(len(bits), program, alarm)
    if alarm:
        end = tuple(schedule(len(bits), program))[-1]
        return Row(patch+src.data, dock.limit(end.start+8), "01", src.right)
    return Row(patch+src.data, src.start-len(patch), "0", src.right)


def observe(bits, program, *, alarm=False, edit=None, backend="auto"):
    """Read all registers and the entire common output history of each bridge.

    A diagnostic edit flips just one working high bit after sampling at age 8.
    The optional stationary detector is sampled near the calculated report date.
    """
    program = tuple(program)
    stages = tuple(schedule(len(bits), program))
    if edit is not None and not 0 <= edit < len(program):
        raise ValueError("expected the index of a stage with an outgoing bridge")
    row = board(bits, program, alarm=alarm)
    return _scan(row, stages, len(program), alarm, edit, backend)


def _scan(row, stages, bridges, alarm, edit, backend):
    final = stages[-1]
    shift = dock.port(final.start+8)-final.window(8, -10, 1)[1] if alarm else 0
    date = dock.date(final.start+8) if alarm else None
    hits = [(t, dock.SITE-shift, len(dock.MARKER))
            for t in range(date-1, date+2)] if alarm else []
    windows = set(hits)
    for i, stage in enumerate(stages):
        windows.add(stage.window(8, -10, 1))
        for j in range(stage.bound+1):
            windows.update(stage.window(464*j+age, -10, 13) for age in (0, 44))
        if i < bridges:
            windows.add(stage.window(8, -209, 199))
            windows.update(stage.window(8+j, -209, 2)
                           for j in range(LEAD+max(map(len, q.pair.MARK))))
    order = sorted(windows)
    flip = None
    if edit is not None:
        t, site, _ = stages[edit].window(8, -10, 1)
        flip = t, site+shift
    engine, data = sample(row, [(t, x+shift, w) for t, x, w in order], backend, flip=flip)
    raw = dict(zip(order, data, strict=True))
    records = []
    for i, stage in enumerate(stages):
        def read(age):
            value = raw[stage.window(age, -10, 13)]
            return duet.State(int(value[2]), int(value[:2], 2)), value[-2:]
        rounds = []
        for j in range(stage.bound+1):
            state, pair = read(464*j)
            rounds.append(state)
            if pair != "00":
                if pair != "01":
                    raise AssertionError("expected marker C")
                break
        else:
            raise AssertionError("no departure inside the fixed count bound")
        terminal = read(464*j+44)[0]
        high = int(raw[stage.window(8, -10, 1)])
        selected = None
        if i < bridges:
            if raw[stage.window(8, -209, 199)] != PLATE:
                raise AssertionError("plate at contact")
            out = "".join(str(min(2, int(raw[stage.window(8+k, -209, 2)], 2)))
                          for k in range(LEAD+max(map(len, q.pair.MARK))))
            if out[:LEAD] != (q.rim.CLOCK*7)[26:26+LEAD]:
                raise AssertionError("wrong common history")
            selected = int(out[LEAD] == "1")
            if not out[LEAD:].startswith(q.pair.MARK[selected]):
                raise AssertionError("wrong outgoing flag")
        records.append(Record(tuple(rounds), high, selected, terminal))
    return Report(engine, tuple(records), date, tuple(k[0] for k in hits if raw[k] == dock.MARKER))


def check(report, bits, program, edit=None):
    """Compare to the source operations only after completing the Rule 30 run."""
    _check(report, bits.count("1"), program, edit)


def _check(report, count, program, edit):
    if len(report.registers) != len(program)+1:
        raise AssertionError("wrong number of registers")
    for i, record in enumerate(report.registers):
        if len(record.rounds) != count+1 or record.high != int(count > 0):
            raise AssertionError("incorrect countdown")
        state = SEED
        for j in range(count+1):
            expected = duet.State(state.flag, state.pair ^ (2 if i == edit and j else 0))
            if record.rounds[j] != expected:
                raise AssertionError((i, j, expected, record.rounds[j]))
            state = duet.State(1-state.flag, (state.pair+1-2*state.flag) % 4)
        h, p = expected
        if i == edit and not count:
            p ^= 2
        if record.terminal != duet.State(1-h, (p+2+2*h) % 4):
            raise AssertionError("wrong terminal arithmetic")
        if i < len(program):
            selected = int(count > 0) ^ int(i == edit)
            if record.selected != selected:
                raise AssertionError("wrong branch")
            count = (program[i].positive if selected else program[i].zero).count("1")
    if report.alarm_date is not None and report.hits != (() if count else (report.alarm_date,)):
        raise AssertionError("wrong alarm")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("banks", nargs="+", help="paired words POSITIVE,ZERO")
    parser.add_argument("--edit", type=int, help="invert one high operand by stage index")
    parser.add_argument("--alarm", action="store_true", help="attach a large fixed zero detector")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    program = tuple(Banks(*s.split(",")) for s in args.banks)
    report = observe(args.bits, program, alarm=args.alarm, edit=args.edit, backend=args.backend)
    print(report)
    check(report, args.bits, program, args.edit)


if __name__ == "__main__":
    main()
