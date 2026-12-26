"""Compute the arithmetic threshold and feed a Quint job list on the same orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.lamp_stop import carrier29_rim_duet_dial as dial
from research.general.lamp_stop import borrow_dock as dock, quint, quint_alarm, quint_wire as wire
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

# Effective boundary pairs at the west of the 13-place field after warmup.
# Hot pairs map to 1, warm to 2 in native inverse coordinates.
HISTORY = "112101010021"


@dataclass(frozen=True)
class Program:
    west: str
    phase: int
    event: int
    site: int
    deadline: int | None
    shift: int

    def install(self, bits, extra=0):
        pins = binary(bits)*88
        pins += "0"*(-len(pins) % 7)
        if self.phase != 23+5*len(pins) or extra < 0:
            raise ValueError("incompatible word or negative extension")
        east = dial.pair.counter.board(pins+"0"*(2233*extra))
        start = -1-self.shift-len(self.west)
        if self.deadline is not None and start != dock.limit(self.deadline):
            raise AssertionError("misaligned western checkerboard")
        return Row(self.west+east.data, start, "01" if self.deadline is not None else "0",
                   east.right)


@lru_cache(maxsize=4)
def prepare(length, p, q, jobs, alarm=False, offset=1):
    """Choose receiver and timing from the width alone, before the input bits."""
    if p not in (0, 1) or q not in (0, 1):
        raise ValueError("expected two operands")
    n = 88*length+(-88*length) % 7
    phase = 23+5*n
    boot = 6+488*n
    if offset not in range(16):
        raise ValueError("expected offset in 0 through 15")
    charges = (61+88*offset) % 128
    duration = 5046+344*charges
    event = boot+duration+1441
    deadline = event+90+wire.time(len(jobs)) if alarm else None
    site = dock.port(deadline)+44-wire.DRIFT*len(jobs) if alarm else 36
    shift = event-(8885+481*charges)-site
    data = quint_alarm.endcap(deadline, False, False) if alarm else ""
    for job in reversed(jobs):
        data = wire._job(job, data, "")
    data = quint._prepare("QQP", quint.CARDS, data)
    data += quint._bits(0x262)[:-1]
    west = dial.bridge._restore(data, 12, HISTORY, alarm)+f"{4377:013b}"
    west = dial.bridge._restore(west, 453, "12", alarm)
    west += f"{dial.checker.CONVERTER:0589b}"
    code = (dial.route.fan.PAD*2+dial.route.fan.FAN[1]
            + "".join(dial.route.GATE[c] for c in (1, p, 1, q, 1, 1))
            + dial.pair.USE*charges + dial.pair.RELEASE + dial.route.fan.PAD*2)
    west = dial.bridge._undo(west, phase+code.count("0"), boot+duration+976, alarm)
    return Program(west+dial.pair.field(code, phase % 29), phase, event, site, deadline, shift)


@dataclass(frozen=True)
class Reading:
    engine: str
    gate: int
    and_bit: int
    event: int
    site: int
    pin: int
    registers: str
    generated: str
    sum_tick: int
    sum_bits: str
    control: int
    actions: str
    detector: int | None
    hits: tuple[int, ...]


def observe(bits, p, q, jobs, *, extra=0, alarm=False, backend="auto",
            offset=1, flip_pin=False, flip_command=None, flip_control=False):
    """Replay the physical inputs, register and four outputs. Flips are diagnostics."""
    jobs = tuple(jobs)
    if flip_pin + flip_control + (flip_command is not None) > 1:
        raise ValueError("choose one diagnostic change")
    if flip_command is not None and flip_command not in range(len(jobs)):
        raise ValueError("no such command")
    u = prepare(len(bits), p, q, jobs, alarm, offset)
    x = u.install(bits, extra)
    r, t = u.site, u.event
    mark = (t, r-13, 14)
    launch = t+90
    # All observation dates are scheduled without consulting the population.
    weights = range(427*extra, 427*extra+len(bits)+1)
    charges = (61+88*offset) % 128
    gates = [t-(5046+344*charges+1441)+4329+2552*i for i in weights]
    probes = [(g, g-5891-u.shift, 1) for g in gates]
    days = [t-8+2552*i+(29*charges+23)*a for i in weights for a in (0, 1)]
    outputs = [(d, d-t+r, 13) for d in days]
    actions = [(d+k, d-t+r+k, 1) for d in days for k in (5, 6)]
    cells = [(launch+522*i, r-40-208*i, 1) for i in range(len(jobs)+1)]
    commands = [(launch+522*i+42, r-66-208*i, 1) for i in range(len(jobs))]
    flip = (t, r) if flip_pin else None
    if flip_command is not None:
        flip = commands[flip_command][:2]
    if flip_control:
        # This diagnostic alone needs the actual handover date.
        if not extra and "1" not in bits and not p & q:
            raise ValueError("control diagnostic needs nonzero effective count")
        day = days[2*bits.count("1")+(p & q)]
        flip = day, day-t+r+9
    date = dock.date(u.deadline) if alarm else None
    alerts = ([(n, dock.SITE, len(dock.MARKER))
               for n in range(date-1, date+2)] if alarm else [])
    windows = sorted([mark]+probes+outputs+actions+cells+commands+alerts)
    engine, raw = sample(x, windows, backend, flip=flip)
    reads = dict(zip(windows, raw, strict=True))
    count = bits.count("1")
    a = int(reads[probes[count]])
    m = 427*extra+count
    out = outputs[2*count+a]
    digits = "".join(reads[out][i] for i in (0, 3, 5, 6))
    pin = int(reads[mark][-1])
    control = int(reads[out][9])
    go = a ^ flip_control
    step = 2*(2*count+a)
    acts = reads[actions[step]]+reads[actions[step+1]]
    expected = ((m+offset*a) % 16) ^ (8 if (m+a > 0 and flip_pin) else 0)
    z, b = expected % 8, expected >> 3
    first = b ^ (z != 7 and (go or z != 0))
    second = b ^ (z == 6 or (go and z == 5))
    if control != 1-a or acts != f"{first}{second}":
        raise AssertionError((m, a, flip_control, control, digits, acts))
    if pin != int(m+a > 0) or a != p & q or int(digits, 2) != expected:
        raise AssertionError((m, a, digits, pin))
    inputs = "".join(reads[k] for k in cells)
    generated = "".join(reads[k] for k in commands)
    state = pin ^ flip_pin
    for i, job in enumerate(jobs):
        if (int(inputs[i]), int(generated[i])) != (state, state ^ job.operand):
            raise AssertionError((i, state, inputs, generated))
        state = job.table(state, job.operand ^ (i == flip_command))
    hits = tuple(k[0] for k in alerts if reads[k] == dock.MARKER)
    if int(inputs[-1]) != state or alarm and hits != (date,)*state:
        raise AssertionError((state, inputs, hits))
    return Reading(engine, gates[count], a, t, r, pin, inputs, generated, out[0],
                   digits, control, acts, date, hits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("p", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("jobs", nargs="*", type=wire.parse)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--alarm", action="store_true", help="build the larger stationary dock")
    parser.add_argument("--offset", type=int, default=1, help="conditional four-bit displacement")
    parser.add_argument("--flip-control", action="store_true")
    parser.add_argument("--flip-pin", action="store_true")
    parser.add_argument("--flip-command", type=int)
    print(observe(**vars(parser.parse_args())))


if __name__ == "__main__":
    main()
