"""Rule 30 unsigned comparison by the first eight-tick word at site zero."""

from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_program import WEST
from research.general.lamp_stop.meter_beacon import listen, WORDS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

TILES = (field("00010"), field("10000"))


def record(a, b):
    """Two disjoint fields, returned in increasing ordinary site order."""
    return TILES[b][31:][::-1] + TILES[a][:31][::-1]


def install(p, q):
    """Fixed periods on both sides, most significant bit nearest the receiver."""
    if len(binary(p)) != len(binary(q)):
        raise ValueError("expected equal widths")
    data = "".join(record(int(a), int(b)) for a, b in zip(p, q, strict=True))
    return Row(data, 21, WEST, record(0, 0))


def execute(p, q, *, backend="auto"):
    """Use the width-only bound proved for these zero-extended inputs.

    Returns (backend, -1/0/1, last tick of the first word or None).
    """
    row = install(p, q)
    through = max(0, 112+120*(len(p)-1))
    name, hit, _ = listen(row, through, backend=backend)
    if hit is None:
        return name, 0, None
    tick, bit = hit
    return name, 2*bit-1, tick


def contact(m, k):
    """A generated carry on the return from mismatch m, at equal slot k."""
    if not 0 <= k < m:
        raise ValueError("expected a matched slot before the first mismatch")
    tick = 30+48*(m-k-1)
    return tick, 20+76*(k+1)+tick-2


def intervene(p, q, k, *, backend="auto"):
    """A separate causal test. The actual comparator does not locate m."""
    row = install(p, q)
    m = next((j for j in range(len(p)) if p[j] != q[j]), None)
    if m is None:
        raise ValueError("a generated comparison bit requires a mismatch")
    t, site = contact(m, k)
    _, cells = sample(row, [(t, site, 1)], backend)
    name, hit, _ = listen(row, 112+120*m, backend=backend, flip=(t, site))
    if hit is None:
        raise AssertionError("edited comparison failed to report")
    return name, (t, site, int(cells[0])), hit


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", help="unsigned binary word, most significant bit first")
    parser.add_argument("q", help="unsigned binary word of the same width")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--change", type=int,
                        help="also change the generated bit at this earlier matched slot")
    args = parser.parse_args()
    name, order, tick = execute(args.p, args.q, backend=args.backend)
    print(name, args.p, "<=>"[order+1], args.q)
    if tick is None:
        print("Site 0 stays silent by the width bound.")
    else:
        print("Site 0", WORDS[int(order > 0)], "ticks", tick-7, "through", tick)
    if args.change is not None:
        _, (t, j, b), (tick, bit) = intervene(args.p, args.q, args.change, backend=args.backend)
        print("Change site", j, "tick", t, "from", b, "to", 1-b)
        print("Site 0", WORDS[bit], "ticks", tick-7, "through", tick)


if __name__ == "__main__":
    main()
