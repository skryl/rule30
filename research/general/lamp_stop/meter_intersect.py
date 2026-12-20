"""Two independently loaded sets. A fixed Rule 30 word signals intersection."""

from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_program import WEST
from research.general.lamp_stop.meter_beacon import listen, WORDS
from research.general.rule30.rule30 import Row, binary


def port(b):
    return "01010001111100010111" if not b else "01011101010001111100"


def record(a, b):
    return f"{0x1f147c:021b}"+port(not b)+port(a)+f"{0x28f8a3e28:035b}"


def install(p, q):
    """Input positions are independent. Extend the two sets with zeros."""
    binary(p)
    binary(q)
    n = max(len(p), len(q))
    pairs = zip(p.ljust(n, "0"), q.ljust(n, "0"), strict=True)
    data = "".join(record(int(a), int(b)) for a, b in pairs)
    return Row(data, 21, WEST, record(0, 0))


def execute(p, q, *, backend="auto"):
    """Return the first shared position and the end of its word, if present."""
    row = install(p, q)
    through = max(0, 102+150*(min(len(p), len(q))-1))
    name, hit, _ = listen(row, through, backend=backend)
    if hit is None:
        return name, None, None
    tick, tag = hit
    k, phase = divmod(tick-102, 150)
    if tag or phase or k < 0:
        raise ValueError("unexpected receiver word or time")
    return name, k, tick


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p")
    parser.add_argument("q")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, k, tick = execute(args.p, args.q, backend=args.backend)
    if k is None:
        print(name, "disjoint")
    else:
        print(name, "site 0", WORDS[0], "ends at", tick, "first shared index", k)


if __name__ == "__main__":
    main()
