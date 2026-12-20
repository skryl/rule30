"""Rule 30 unsigned comparison by the first eight-tick word at site zero."""

from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_program import WEST
from research.general.lamp_stop.meter_beacon import listen, WORDS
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


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", help="unsigned binary word, most significant bit first")
    parser.add_argument("q", help="unsigned binary word of the same width")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, order, tick = execute(args.p, args.q, backend=args.backend)
    print(name, args.p, "<=>"[order+1], args.q)
    if tick is None:
        print("Site 0 stays silent by the width bound.")
    else:
        print("Site 0", WORDS[int(order > 0)], "ticks", tick-7, "through", tick)


if __name__ == "__main__":
    main()
