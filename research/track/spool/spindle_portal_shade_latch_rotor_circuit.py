"""A positive two-input program connecting two eight-state processors.

The first processor supplies the initial carry or controller state.
The last one reads the generated score plus a final label test. The
reader samples all candidate score positions in a single physical run.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_quartet as quartet
from research.bobbin.relay import bobbin_relay_rail_twin_quartet_binary as binary
from research.bobbin.relay import bobbin_relay_rail_twin_quartet_transducer as transducer
from research.bobbin.relay.bobbin_relay_rail_twin_race import PULSE
from research.general.orbits.orbits import sample
from research.watch_head.feed.watch_head_feed import _inverse
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor import state
from research.track.spool.spindle_portal_shade_latch_rotor_bits import RAW
from research.track.spool.spindle_portal_shade_latch_rotor_bits_cycle import _lead
from research.track.spool.spindle_portal_shade_latch_rotor_control import ACTS
from research.track.spool.spindle_portal_shade_latch_rotor_drive import Drive
from research.track.spool.spindle_portal_shade_latch_rotor_feed_return import prepare

SPAN = 17353
TICKS = 12975
LEFT = (222, 225, 2908, 2911)
RIGHT = (5594, 5597, 8220, 8223, 10846, 10849)
LABEL = {"100": "A", "001": "B", "101": "C", "011": "D"}


@lru_cache(maxsize=4)
def adder(x, y):
    """A full adder in increasing physical site order."""
    swap, _ = quartet._pack("S", 6)
    post, end = quartet._pack("TTTTTTCCMSMTSTT", 6)
    result = post+binary.literal(y)*3+(swap+binary.literal(x))*2
    assert end+2*45+5*binary.TICKS == 6+TICKS and len(result) == SPAN
    return result


@dataclass(frozen=True)
class Circuit:
    drive: Drive
    tick: int
    ray: int
    length: int
    add: bool

    def port(self, k):
        dt, dn = (TICKS, SPAN) if self.add else (transducer.TICKS, transducer.SPAN)
        return self.tick+k*dt, self.ray+k*dn


@lru_cache(maxsize=8)
def finish(t, flag, code, mask):
    """Extend the six-tick template by complete pulses with preload_fast."""
    if t < 6 or t % 15 != 6:
        raise ValueError("expected a nonnegative date at phase six")
    bits, period, clock, ray = prepare(6, flag, code, mask)
    extra = t-6
    clock += extra
    length = ray+713*((clock+119)//120)
    assert length >= len(bits) and (length-len(bits)) % 713 == 0
    target = period[::-1]*((length-len(bits))//713)+bits
    # The six most recent inverse steps were applied in prepare(6).
    # preload_fast takes chronological pairs with the near bit lowest.
    trits = (PULSE[6:]+PULSE[:6])[::-1]
    drive = tuple((0, 2, 1)[int(c)] for c in trits)
    return _inverse(target, extra, drive), period, clock, ray


def build(x, y, z, code, mask, u, v, flag, second, query, rules=None):
    """Use a full adder by default, or one three-state rule per operand pair."""
    if any(a not in (0, 1) for a in (x, y, z)):
        raise ValueError("expected three initial bits")
    if len(u) != len(v) or set(u+v)-set("01"):
        raise ValueError("expected two equal-length binary streams")
    if rules is not None and len(rules) != len(u):
        raise ValueError("expected one rule per instruction")
    # The compact loader normally puts two constant high slots after
    # the selector. Stop at the selector to expose its A/C carry pair.
    lead, initial = _lead(code, mask)
    raw = RAW.translate(str.maketrans("xyz", f"{int(x)}{int(y)}{int(z)}"))
    seed = lead[2*binary.SPAN:]+raw[::-1]+"00"
    start = initial-2*binary.TICKS
    if rules is None:
        records = [adder(a, b) for a, b in zip(u, v, strict=True)]
        elapsed = TICKS*len(u)
    else:
        records = [transducer.record(r, int(a), int(b)) for r, a, b in zip(rules, u, v, strict=True)]
        elapsed = transducer.TICKS*len(u)
    # A final low slot puts C and D on the charging side of the exit.
    body = binary.literal("0")+"".join(reversed(records))+seed
    t = start+elapsed+binary.TICKS
    bits, period, clock, ray = finish(t, flag, second, query)
    data = bits+body
    row = Row(data, 1-len(data), period, "0")
    t, n = t+770, len(body)+1064
    frames = [(t, t-n-8, 9)]
    for k in second:
        op = ACTS[k]
        t += len(op.trace)
        n += op.width
        frames.append((t, t-n-8, 9))
    drive = Drive(row, tuple(frames), clock, len(body)+ray)
    return Circuit(drive, start, len(seed), len(u), rules is None)


def _probes(t, n, k, add):
    for r in range(k+1):
        a = t+15*r+10
        group = [(a, a-n+2, 1)]+[(a+j, a+j-n+1, 1) for j in (3, 6, 8)]
        if add:
            b = t+10443+15*r+13
            group.append((b, b-n-13954, 1))
        yield group


def replay(machine, visits=1, backend="auto"):
    """Return count and label visits, sum bits, second states and the final decision."""
    if visits < 1:
        raise ValueError("expected a positive visit count")
    d = machine.drive
    groups = [list(_probes(*machine.port(k), k, machine.add and k < machine.length))
              for k in range(machine.length+1)]
    probes = {w for group in groups for cells in group for w in cells}
    contacts = [d.probe(k) for k in range(1, visits+1)]
    windows = sorted(probes.union(d.header, [(*d.decision, 1)], contacts))
    engine, samples = sample(d.row, windows, backend)
    raw = dict(zip(windows, samples, strict=True))
    readings, digits = [], []
    for group in groups:
        count = next(i for i, q in enumerate(group) if raw[q[0]] == "0")
        cells = group[count]
        readings.append((count, LABEL["".join(raw[q] for q in cells[1:4])]))
        if len(cells) == 5:
            digits.append(raw[cells[4]])
    frames = tuple(state(raw[q]) for q in d.header)
    return (engine, readings, "".join(digits), frames, int(raw[(*d.decision, 1)]),
            "".join(raw[q] for q in contacts))


def main():
    cli = ArgumentParser(description=__doc__)
    for k in "xyz":
        cli.add_argument(k, type=int, choices=(0, 1))
    cli.add_argument("first")
    cli.add_argument("gate", type=lambda s: int(s, 0))
    cli.add_argument("u", help="least significant bit first")
    cli.add_argument("v", help="least significant bit first")
    cli.add_argument("flag", type=int, choices=(0, 1))
    cli.add_argument("second")
    cli.add_argument("query", type=lambda s: int(s, 0))
    cli.add_argument("--rules", nargs="+", help="one twelve-digit three-state rule per bit pair")
    cli.add_argument("--visits", type=int, default=2)
    cli.add_argument("--backend", default="auto")
    a = cli.parse_args()
    rules = None if a.rules is None else [transducer.parse(r) for r in a.rules]
    machine = build(a.x, a.y, a.z, a.first, a.gate, a.u, a.v, a.flag, a.second, a.query, rules)
    engine, readings, digits, frames, answer, contacts = replay(machine, a.visits, a.backend)
    print(engine, "count and label", readings, "sum bits", digits)
    print("states", *frames, "decision", answer, "visits", contacts)


if __name__ == "__main__":
    main()
