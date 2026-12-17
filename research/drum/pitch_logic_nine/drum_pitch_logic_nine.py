"""A nine-way line with a real 54-block Rule 30 transducer.

replay reads a single unmodified orbit. assisted copies all data lamps back
at fixed dates by external interventions. service skips empty slots using
the measured finite transfer table. Neither implements physical storage.
"""
from research import REPO_ROOT
from argparse import ArgumentParser
from collections import deque
from functools import cache
from pathlib import Path
import re
from typing import NamedTuple

from research.drum.pitch_logic.drum_pitch_logic import tables
from research.drum.pitch_logic_selector.drum_pitch_logic_selector import Contact, prefix
from research.general.orbits.orbits import sample
from research.penta.counter.penta_counter import TRANSFER, encode
from research.penta_toll_swift.overview.penta_toll_swift import triple
from research.penta_toll_swift.nine.penta_toll_swift_nine import Nine, panel
from research.penta.triad.penta_triad import base, toggle
from research.general.rule30.rule30 import Row

MODES = ("skip", "oneLow", "oneHigh", "choose", "triple", "stop")
TICKS, SHIFT = 39*54, 18*54


@cache
def recipes():
    """Load the western commands only. Rule 30 supplies the transitions."""
    text = REPO_ROOT.joinpath("Rule30").joinpath("DrumPitchLogicNine.lean").read_text()
    packed = re.findall(r"0x[0-9a-fA-F]+", text.split("def recipe ")[1].split("def unpack")[0])
    if len(packed) != 36:
        raise ValueError("unexpected recipe count")
    return tuple(int(n, 16) for n in packed)


class Card(NamedTuple):
    mode: str
    toggle: bool
    side: int

    def commands(self):
        if self.toggle not in (False, True) or self.side not in range(3):
            raise ValueError("expected a bit and a trit")
        v = recipes()[6*MODES.index(self.mode)+3*self.toggle+self.side]
        ops = (0,) + tuple(v >> (5*i) & 31 for i in range(53))
        if max(ops) >= 18 or v >> 265:
            raise ValueError("invalid recipe")
        triples = tables()[0]
        return tuple(q for op in ops for q in triples[op])


def card_at(code, j):
    token, side = code.read(j)
    return Card(panel(code.program, token)[0], toggle(code.program, token), side)


def _read(row, backend, j, card, b, q, flips=(), *, edited=False):
    """Read one slot, including all 53 inner pins and the next two registers."""
    t, x = TICKS*j, -SHIFT*j-1
    pins = [(t+39*i, x-18*i, 4 if i % 54 == 0 else 1) for i in range(55)]
    lamps = [(t+234*k+39*i+8, x-108*k-18*i, 1) for k in range(9) for i in (2, 3)]
    points = sorted(pins+lamps)
    name, data = sample(row, points, backend, flips=flips)
    raw = dict(zip(points, data))
    if raw[pins[0]][::3] != f"{0 if edited else b}{q}" or any(raw[p] != "0" for p in pins[1:-1]):
        raise AssertionError(("pin", j, b, q, raw[pins[0]]))
    sends = "".join(raw[p] for p in lamps[::2])
    reports = "".join(raw[p] for p in lamps[1::2])
    bits = triple(card.mode, q, b)
    expected = "".join(bits[k//3] if k % 3 == card.side else "0" for k in range(9))
    alarm = int(card.mode == "stop" and b and not q)
    if sends != expected or reports != str(alarm)+"0"*8:
        raise AssertionError(("lamps", j, card, b, q, sends, reports))
    after = raw[pins[-1]][::3]
    if after != f"0{q ^ (b & card.toggle)}":
        raise AssertionError(("register", j, after))
    return name, Contact(b, q, reports, sends), int(after[1])


@cache
def replay(card, b, q, backend="auto", right="0"):
    """Patch the initial row once. No writes during evolution."""
    if b not in (0, 1) or q not in (0, 1):
        raise ValueError("expected two bits")
    start, text = prefix((card,), backend)
    cells = list(text)
    cells[-1-start], cells[2-start] = str(int(b)), str(int(q))
    return _read(Row("".join(cells), start, "0", right), backend, 0, card, int(b), int(q))


def ray(j):
    """Left edge 6j−1, same left-moving light ray as the receiving pin."""
    return 564*j, 570*j-1, 1


def payload(bits, backend="auto"):
    """Encode initial highs for slots 1 onward in six cells each, from x=5."""
    if set(bits) - {"0", "1"}:
        raise ValueError("expected a binary word")
    cells = ["0"]*(6*len(bits))
    for j in range(len(bits), 0, -1):
        observed = sample(Row("".join(cells), 5), [ray(j)], backend)[1][0]
        if observed != bits[j-1]:
            cells[6*(j-1)] = "1"
    return "".join(cells)


def from_row(program, period, east, backend="auto"):
    """The only variable input to this assisted film is the eastern patch."""
    program = tuple(program)
    start, text = prefix(program, backend)
    row = Row(text+east, start)
    points = [ray(j) for j in range(len(program))]
    raw = sample(row, points, backend)[1]
    preload = {j for j, b in enumerate(raw) if b == "1"}
    data = assisted(program, period, preload, backend, east=east)
    flips = [(TICKS*j, -SHIFT*j-1) for j, e in enumerate(data) if e.incoming]
    if sample(row, points, backend, flips=flips)[1] != raw:
        raise AssertionError("an intervention reached a preload sample")
    return raw, data


def assisted(program, period, preload, backend="auto", *, east=""):
    """Copy every lamp k of slot j to period+9*j+k, OR with finite preload.

    The host uses actual lamp readings, including false ones. Each sample
    includes the full history of high writes, made after reading the pin.
    """
    program = tuple(program)
    preload = set(preload)
    if not program or period < 1 or any(i < 0 for i in preload):
        raise ValueError("need a program, positive delay and nonnegative dates")
    start, text = prefix(program, backend)
    row = Row(text+east, start)
    q = 0
    history, flips = [], []
    for j, card in enumerate(program):
        b = int(j in preload)
        if j >= period:
            s, k = divmod(j-period, 9)
            b |= int(history[s].sends[k])
        if b:
            flips.append((TICKS*j, -SHIFT*j-1))
        _, data, q = _read(row, backend, j, card, b, q, flips, edited=True)
        history.append(data)
    return history


class Event(NamedTuple):
    slot: int
    token: tuple
    phase: int
    sent: tuple
    alarm: int | None


def service(code, pc, x, y, visits, backend="auto"):
    """Sparse external model. Use only high dates and measured transfer bits."""
    word = base(encode(pc, x, y))
    pending = deque(code.period*(len(word)+i)+code.root(a) for i, a in enumerate(word))
    q = 0
    for _ in range(visits):
        if not pending:
            return
        j = pending.popleft()
        card = card_at(code, j)
        _, data, q = replay(card, 1, q, backend)
        dates = tuple(code.period+9*j+k for k, high in enumerate(data.sends) if high == "1")
        if pending and dates and pending[-1] >= dates[0]:
            raise AssertionError("overlapping returns")
        pending.extend(dates)
        alarm = TICKS*j+125 if data.reports[0] == "1" else None
        yield Event(j, code.read(j)[0], q, dates, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--visits", type=int, default=125)
    parser.add_argument("--x", type=int, default=1)
    args = parser.parse_args()
    machine = Nine(TRANSFER)
    events = list(service(machine, 0, args.x, 0, args.visits))
    hits = [(i, e.alarm) for i, e in enumerate(events) if e.alarm is not None]
    print("external line, sparse replay", "period", machine.period, "visits", len(events),
          "reports", len(hits), "first (visit, tick)", hits[0] if hits else None)
