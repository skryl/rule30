"""Run signed unit updates, destructive tests and Toffoli transfers on Rule 30.

Each test writes its answer to one raw site. Its receiver uses that
bit for the next instruction. Fbc maps a one-bit register H to
C xor (H and B). Ordinary runs leave the orbit untouched.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_ripple import HISTORY, NEUTRAL
from research.bobbin.relay.bobbin_relay_rail_twenty_three_tally import BLOCK
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


SHORT = {"P": (0x3A34, "001220"), "Z": (0x763D0, "201220")}
TABLES = {
    # Keys in the order q=0, q=1, q>=2.
    "000": (0x1696, 0xBF28, "1212121212201220"),
    "001": (0x3A47, 0x6C86, "0212212122001220"),
    "010": (0x165C, 0xB262, "1212121212201220"),
    "011": (0x1DA6, 0x1D11, "0020202020201220"),
    "100": (0x1DA6, 0x12640, "2200020202001220"),
    "101": (0x165C, 0xD589, "1220122012201220"),
    "110": (0x3A47, 0x138C9, "2202121212201220"),
    "111": (0x1696, 0xD045, "1220122012201220"),
}
ADD = {"".join(k): int(v[::-1], 2) for k, v in BLOCK.items()}
QUAD = {"F"+f"{v:02b}" for v in range(4)}
WEST = f"{NEUTRAL:020b}"[::-1]
Q = HISTORY[::-1]
HISTORY_96 = ("2222212121200121200212212002121222121220001220"
              "12202122212012202002120202122202121220212122202121")
RECEIVER = int(field("00010000")[::-1], 2)


def dimensions(op):
    """Return elapsed ticks, ray stride and location of the generated bit."""
    if op in ADD:
        return 228, 336, None
    if op in SHORT:
        return 92, 137, (6, 2)
    if op in TABLES:
        return 102, 149, (16, 14)
    if op in QUAD:
        return 164, 248, (66, 95)
    raise ValueError(f"unknown operation {op!r}")


def append(builder, op):
    dimensions(op)
    if op in ADD:
        builder.append(ADD[op], 336, HISTORY*19)
    elif op in QUAD:
        b, c = map(int, op[1:])
        builder.append(int(field("0000")[::-1], 2), 56, (Q+Q[:8])[::-1])
        gate = 0x1AC724E21 | (4 << 33) | (b << 38) | (c << 39) | (1 << 40)
        builder.append(gate | (0x200ACB373D98C2F1555 << 42), 116, HISTORY_96[::-1])
        builder.append(int(field("10000")[::-1], 2), 76, HISTORY*4)
    else:
        if op in SHORT:
            head, prior = SHORT[op]
            width = 19
        else:
            low, high, prior = TABLES[op]
            head, width = low | (high << 14), 31
        builder.append(head, width, (prior+"12")[::-1])
        builder.append(RECEIVER, 118, HISTORY*7)


@lru_cache(maxsize=16)
def stock(ops: tuple[str, ...]):
    """Compile commands alone. The final padding fixes both exterior phases."""
    builder = _Compiler()
    for op in ops:
        append(builder, op)
    if builder.depth:
        builder.append(0, -builder.width % 20, HISTORY[:(-builder.depth % 12)])
        target = masks(HISTORY*(builder.depth//12))
        for _ in range(builder.depth+1):
            if builder.planes == target:
                break
            builder.append(NEUTRAL, 20, "")
        else:
            raise RuntimeError("the western clock failed to synchronize")
    return builder.word, builder.width


def install(ops, carry=0) -> Row:
    if carry not in (0, 1):
        raise ValueError("the initial value must be zero or one")
    word, width = stock(tuple(ops))
    return Row(f"{(word << 16) | HEAD[carry]:0{width+16}b}", -width-15, WEST)


def schedule(ops):
    t, n, limit = 0, 16, 0
    for op in ops:
        dt, dn, where = dimensions(op)
        pin = None
        if where:
            tick, ray = t+where[0], n+where[1]
            pin = tick, tick-ray
        yield op, t, n, limit, pin
        t, n = t+dt, n+dn
        limit = limit+1 if op in ADD else 0
    yield "end", t, n, limit, None


@dataclass(frozen=True)
class Event:
    op: str
    tick: int
    ray: int
    value: int
    pin: tuple[int, int] | None
    signal: int | None


def read(row: Row, ops, *, trial=None, backend="auto"):
    """Read a single run, including marker positions and the raw contacts.

    Use a separate trial to invert one contact immediately after sampling it.
    No truth table or arithmetic result is evaluated to select the readings.
    """
    stages = list(schedule(ops))
    if trial is not None and (trial not in range(len(stages)) or stages[trial][4] is None):
        raise ValueError("trial must select a test or Toffoli operation")
    flip = None if trial is None else stages[trial][4]
    keys = set()
    for _, t, n, limit, pin in stages:
        for i in range(limit+1):
            for d in (6, 9):
                u = t+12*i+d
                keys.add((u, u-n+1))
        if pin is not None:
            keys.add(pin)
    probes = sorted(keys)
    engine, data = sample(row, [(t, x, 1) for t, x in probes], backend, flip=flip)
    raw = dict(zip(probes, map(int, data), strict=True))
    events = []
    for op, t, n, limit, pin in stages:
        for i in range(limit+1):
            u = t+12*i+6
            c = raw[u, u-n+1]
            if not (c and raw[u+3, u+4-n]):
                break
        else:
            raise ValueError("no marker within the legal range")
        q = 2*i+c
        if op == "-1" and q == 0:
            raise ValueError("decrement would make the register negative")
        if op in QUAD and i:
            raise ValueError("Fbc requires a one-bit register")
        events.append(Event(op, t, n, q, pin, raw.get(pin)))
    return engine, events


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops", nargs="*", default="+1 +1 001 F11 +1 010 F10 +1 -1 P F11 Z".split())
    parser.add_argument("--carry", type=int, choices=(0, 1), default=0)
    parser.add_argument("--trial", type=int, help="also flip the contact of this operation index")
    args = parser.parse_args()
    row = install(args.ops, args.carry)
    for trial in ([None] if args.trial is None else [None, args.trial]):
        engine, events = read(row, args.ops, trial=trial)
        print("ordinary" if trial is None else f"diagnostic {trial}", engine)
        print(" j    op    tick    ray    value   contact (tick, site)   bit")
        for j, e in enumerate(events):
            pin = "-" if e.pin is None else str(e.pin)
            z = "-" if e.signal is None else str(e.signal)
            print(f"{j:2} {e.op:>5} {e.tick:7} {e.ray:6} {e.value:8} {pin:>22} {z:>5}")


if __name__ == "__main__":
    main()
