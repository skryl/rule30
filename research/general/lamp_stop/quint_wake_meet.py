"""Single-column alarms for two gates and an arbitrary-width ripple adder.

The input compiler uses truth table codes and local operand masks. No expected
answer enters the detector. The native scan starts at tick zero. The Lean
theorems also cover every tick after the finite scan.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.general.grid_revisit.grid_revisit_clock_rail_beat_gate import idle
from research.general.lamp_stop import quint_wake as wake, quint_wake_ripple as ripple
from research.general.orbits.orbits import cone, first, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse

WORD = "10010001001"
PLATE = (0x2044, 0x19066, 0x3296, 0x9EB8, 0xFFE66, 0x3C334B0,
         0x55048, 0x3AC96, 0x24FDC, 0, 0x1BAFDC, 0x30FDC, 0x7448,
         0x5B448, 0x9386, 0x24D6)


@dataclass(frozen=True)
class Geometry:
    contact: int
    anchor: int
    pin: int
    arrival: int


def layout(m=19):
    """Choose the shortest certified separation for this contact time."""
    if m < 19:
        raise ValueError("the first gate requires m >= 19")
    contact = 6840+180*(m+1)
    finish = contact+1440
    k = (5*finish+16+59)//60
    anchor = 480+60*k
    return Geometry(contact, anchor, anchor+60*(m+39), finish+180*k)


def _edge(t, i):
    return str(idle(t+4, i)+2*idle(t+4, i+1))


@lru_cache(maxsize=16)
def launcher(m, g):
    """Prepare only the western command. The two inputs arrive from the east."""
    geo = layout(m)
    t = geo.contact
    width = geo.anchor+4-t
    shared = ripple.field(-23, 23)+wake.PATCH[0][0][:5]
    goal = ripple.field(5-width, width-28)+wake.bits(int(shared[::-1], 2) ^ PLATE[g], 28)
    drive = "".join(_edge(i, i-t+5) for i in range(t-5))+"30303"
    return ripple.inverse(goal, drive)+ripple.field(width+1, geo.pin-width-1)


def program(f, g, b, c, m=19):
    """Uncapped row. At the end of the first 101, site 64 reads g(b,f(b,c))."""
    geo = layout(m)
    if g not in range(16):
        raise ValueError("the second instruction must be between 0 and 15")
    launch = wake.full(geo.pin//60, f, b, c)
    data = launcher(m, g)+launch.data
    return Row(data, 1, ripple.STOCK[0]+ripple.STOCK[:0:-1], launch.right)


@lru_cache(maxsize=3)
def cap(arrival):
    """Western closing patch prepared only from the inactive reference history."""
    cutoff = arrival+184
    drive = "".join(_edge(t, t-cutoff) for t in range(arrival))
    z = int((ripple.field(-184, 184)+wake.PATCH[1][0])[::-1], 2)
    suffix = []
    for _ in range(184):
        suffix.append(str(z & 3))
        z ^= (z >> 1) | (z >> 2)
    return _inverse("10", cutoff, drive+"".join(suffix))


def close(row, arrival):
    cutoff = arrival+184
    patch = cap(arrival)
    rest = cone(row, -cutoff, row.start+len(row.data))
    return Row(patch+rest, -cutoff-len(patch), "01", row.right)


def opcodes(f, g):
    """The equality instruction leaves both registers live. To normalize its
    first output to one, use XOR with the complemented first instruction.
    """
    if f not in range(16) or g not in range(16):
        raise ValueError("expected two four-bit truth tables")
    return (15-f, 6) if g == 9 else (f, g)


def cpu(f, g, b, c, m=19):
    return close(program(*opcodes(f, g), b, c, m), layout(m).arrival)


def panel(a, b, carry=0):
    """Return the capped adder, receiver date and raw digit windows.

    Timing compensation uses only the count of equal digit pairs. It has
    no access to the initial carry or the value of any equal digit.
    """
    pairs = ripple.digits(a, b)
    arrival = 180*(208*len(pairs)+1)
    offset = 60*(208*len(pairs)+1+sum(p != 1 for p in pairs))
    row = ripple.load(a, b, carry)
    shifted = Row(row.data, row.start+offset, row.left, row.right)
    windows = [(t, j+offset, n) for t, j, n in ripple.windows(a, b)]
    return close(shifted, arrival), arrival, windows


def scan(row, arrival, *, extra=240, backend="auto"):
    """Return the last tick of the first match, or None within the scan."""
    if extra < 0:
        raise ValueError("extra ticks must be nonnegative")
    return first(row, WORD, arrival+184+extra, backend, site=0, vertical=True)


def truth(f, b, c):
    return (f >> (2*b+c)) & 1


def verify_all(m=19, backend="auto"):
    """Check both orders of all opcodes against a direct truth-table oracle."""
    t = layout(m).arrival
    hits = 0
    for g, f, b, c in product(range(16), range(16), range(2), range(2)):
        engine, end = scan(cpu(f, g, b, c, m), t, backend=backend)
        expected = truth(g, b, truth(f, b, c))
        if end != (t+182 if expected else None):
            raise AssertionError((f, g, b, c, end, expected))
        hits += end is not None
    return engine, hits


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("gate", nargs="*", type=int, help="first opcode, second opcode, b, c")
    parser.add_argument("--m", type=int, default=19)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--all", action="store_true", help="replay 1,024 gated rows")
    modes.add_argument("--add", nargs=3, metavar=("A", "B", "CARRY"))
    args = parser.parse_args()
    if args.gate and (args.all or args.add):
        parser.error("choose a gate program, --add or --all")
    if args.all:
        engine, hits = verify_all(args.m)
        print(f"{engine}  1024 boards  {hits} hits  {1024-hits} quiet")
        return
    if args.add:
        a, b, c = args.add
        row, arrival, windows = panel(a, b, int(c))
        _, digits = sample(row, windows)
        print("raw sum including carry", "".join(reversed(digits)))
    else:
        if len(args.gate) != 4:
            parser.error("supply two opcodes followed by two input bits")
        f, g, b, c = args.gate
        row = cpu(f, g, b, c, args.m)
        geo = layout(args.m)
        arrival = geo.arrival
        _, taps = sample(row, [(6840, geo.pin-2280+75, 1),
                               (geo.contact, geo.anchor+75, 1),
                               (arrival+6, 64, 1)])
        print("physical opcodes", *opcodes(f, g))
        print("first result, received bit, final output", *taps)
    engine, end = scan(row, arrival)
    print(engine, "site 0", WORD,
          f"at ticks {end-10}..{end}" if end is not None else f"absent through {arrival+424}")


if __name__ == "__main__":
    main()
