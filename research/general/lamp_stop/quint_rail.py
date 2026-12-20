"""Mixed Boolean and unbounded counter blocks in a single Rule 30 orbit.

A bare job such as XOR:1 applies a Boolean table. A job such as R:1++--
starts with zero and the live marker, executes a clock-rail program, and
returns its zero test. Decrement of an empty counter is outside the model.
"""

from dataclasses import dataclass

from research.bobbin.relay import bobbin_relay_rail_twin_guard as guard
from research.bobbin.relay.bobbin_relay_rail_twin_race import ADAPTER, MINUS, PLUS, PULSE
from research.general.grid_revisit.grid_revisit_clock_rail_restart import FORK, STEPS
from research.general.lamp_stop import borrow_dock, quint, quint_alarm, quint_twin as twin
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.turn.hidden_tile_turn import MARKER

ENTRY = "002021"
EXIT = (0x560EE, 19, "2121212")


@dataclass(frozen=True)
class Rail:
    program: str

    def __post_init__(self):
        if set(self.program)-STEPS.keys():
            raise ValueError("expected a counter program over +-.?!10")

    @property
    def ticks(self):
        return 17+sum(STEPS[x][1] for x in self.program)

    @property
    def shift(self):
        return self.ticks-38-sum(STEPS[x][0] for x in self.program)


def parse(word):
    return Rail(word[2:]) if word.upper().startswith("R:") else twin.parse(word)


def _trits(data, past):
    # Rail histories list the most recent incoming trit first. The inverse
    # takes two-bit pressures in chronological order.
    return _inverse(data, len(past), past[::-1].translate(str.maketrans("012", "023")))


def _block(data, word, width, past):
    if past:
        data = _trits(data, past)
    return data+f"{word:0{width}b}"


def _rail(data, program):
    data = _block(data, *EXIT)
    for x in reversed(program):
        if x in guard.CODES:
            for i, bit in reversed(tuple(enumerate(guard.CODES[x]))):
                data = _block(data, MINUS, 713, PULSE*(33+i))
                data = _block(data, guard.GUARDS[int(bit)], 195, PULSE*9)
        else:
            data = _block(data, PLUS if x in "!0" else MINUS, 713, PULSE*33)
            if x in "?!":
                data = _block(data, FORK, 11, "")
    return _trits(_block(data, *ADAPTER), ENTRY)


def path(script):
    """Cumulative (tick, endpoint shift) at every instruction, including exit."""
    t, j = 0, 0
    yield t, j
    for a in script:
        dt, dx = (a.ticks, a.shift) if isinstance(a, Rail) else (twin.PERIOD, twin.DRIFT)
        t, j = t+dt, j+dx
        yield t, j


def install(script, bit=0, *, j=0, east="0", alarm=False):
    """Place literal operations and fixed histories, without evaluating a counter."""
    if bit not in (0, 1):
        raise ValueError("expected a single initial bit")
    script = tuple(script)
    t, shift = tuple(path(script))[-1]
    d = t+7
    if alarm:
        j = borrow_dock.port(d)+8-shift
        data = quint_alarm.endcap(d, False, False)
    else:
        data = "10" if (j+shift) % 2 else "1"
    for a in reversed(script):
        if isinstance(a, Rail):
            data = _rail(data, a.program)
        else:
            data = quint._prepare((a.mask,), twin.CARDS, data)
            if data[-1] != "0":
                raise AssertionError("unexpected armed operand")
            data = data[:-1]+str(int(a.operand))
    data += quint._bits(quint.INITIAL[1 if bit else 3])
    start = j+1-len(data)
    if start % 2 or (alarm and start != borrow_dock.limit(d)):
        raise AssertionError("misaligned exterior")
    return Row(data, start, "01", east)


@dataclass(frozen=True)
class Result:
    engine: str
    inputs: str
    commands: str
    date: int | None
    hits: tuple[int, ...]


def replay(script, bit=0, *, j=0, east="0", alarm=False, flip=None, scan=False, backend="auto"):
    """Flip one generated instruction or marker after recording it, if requested."""
    script = tuple(script)
    y = install(script, bit, j=j, east=east, alarm=alarm)
    j = y.start+len(y.data)-1
    stages = tuple(path(script))
    inputs = [(t, j+x-4, 1) for t, x in stages]
    commands = [(t+6, j+x-7, 1) if isinstance(a, Rail) else (t+20, j+x-13, 1)
                for a, (t, x) in zip(script, stages[:-1], strict=True)]
    if flip is not None and flip not in range(len(commands)):
        raise ValueError("expected a command index")
    edit = commands[flip][:2] if flip is not None else None
    dates, date = [], None
    if alarm:
        date = borrow_dock.date(stages[-1][0]+7)
        dates = [(r, borrow_dock.SITE, len(MARKER))
                 for r in range(0 if scan else date-1, date+2)]
    windows = sorted(inputs+commands+dates)
    engine, raw = sample(y, windows, backend, flip=edit)
    probes = dict(zip(windows, raw, strict=True))
    return Result(engine, "".join(probes[q] for q in inputs),
                  "".join(probes[q] for q in commands), date,
                  tuple(q[0] for q in dates if probes[q] == MARKER))


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("script", type=parse, nargs="*", help="e.g. R:1+- XOR:1 R:1")
    cli.add_argument("--bit", type=int, default=0, choices=(0, 1))
    cli.add_argument("--alarm", action="store_true")
    cli.add_argument("--scan", action="store_true")
    cli.add_argument("--flip", type=int, help="index of the command pin to invert")
    args = cli.parse_args()
    print(replay(args.script, args.bit, alarm=args.alarm, scan=args.scan, flip=args.flip))
