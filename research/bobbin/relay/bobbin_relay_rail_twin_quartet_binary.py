"""Two positive copies of one program bit select a four-state permutation.

A slot always lasts 1965 ticks and spans 2626 rays. Both options preserve
the upper count. The command bits are direct positive projections. The
independent initialization flag still selects the full two-pattern field
of the four-state loader. No rule changes or interventions are used.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_quartet as quartet
from research.general.lamp_stop.quint_digit import traces
from research.general.rule30.rule30 import Row

SPAN = 2626
TICKS = 1965
PINS = (222, 225)
ACTIONS = ("CADB", "ACDB")
LOW = int(
    "306149877f0a8b8f06149877f0a8b8f0614971ff29da588d37f4c677e3fd70f949eaecf203d70f949eaecf20"
    "3d70f949eaecf203d70f9407aea6f06149877f0b0d7684d6d2c469bfa6204d6d2c469bfa6204d6d2c469bfa6"
    "204d6d2c469bfa6204d7f4b1469afe98cefc7fadb3c80f5c3e527abb3c80f5c3e527abb3c80f5c3e527abb3c"
    "a03d40c45f0a92e3a11209319df8ff5c3e527abb3c80f5c3e527abb3c80f5c3e527abb3c80f5c3e527ab87ca"
    "03d7537830a8b8f06149877f0a8b8f06149877f0a8b8f06149877f0a8b8f06149877f0b0d7684d6d2c409a99"
    "44cf9407abb3c80f570f949eaecf203d70f949eaecf203d70f949eaecf293d5b882c0292e3c185261dfc2a2e"
    "3c185261dfc2a2e3c185261dfc2a2e3c185261dfc2a2e3fe53b4b11a6b69601de27abb3c80f56e20b00a4c3b"
    "061525c6a06fe96586407abb3c80f5c3e5eedf70e", 16)


@lru_cache(maxsize=2)
def literal(bit):
    """One initial record in increasing site order."""
    if bit not in "01" or len(bit) != 1:
        raise ValueError("expected one binary instruction")
    value = LOW | sum(int(bit) << i for i in PINS)
    return f"{value:0{SPAN}b}"


def initial(program, data, flag, period="0"):
    """Any finite positive command field followed by a fixed repeating part."""
    if not period:
        raise ValueError("expected a nonempty repeating program")
    loader = quartet.initial("", data, flag).data
    stock = "".join(literal(bit)[::-1] for bit in period)
    patch = "".join(literal(bit) for bit in reversed(program))+loader
    return Row(patch, 1-len(patch), stock, "0")


def port(j):
    return 891+TICKS*j, 1223+SPAN*j


def pins(j):
    """Exactly the two physical sites initially set to command bit j."""
    if j < 0:
        raise ValueError("expected a nonnegative index")
    return tuple(-port(j)[1]-i for i in PINS)


def observe(row, count, *, backend="auto"):
    """External two-cell trace reader for a run with zero initial upper count."""
    if count < 0:
        raise ValueError("expected a nonnegative command count")
    engine, raw = traces(row, [port(j) for j in range(count+1)], 28, backend=backend)
    return engine, [quartet.decode(s) for s in raw]


def _advance(value, bit):
    return "".join(ACTIONS[int(bit)][ord(c)-65] for c in value)


@lru_cache(maxsize=1)
def pairs():
    """All 24 by 24 permutation pairs with one common 11-slot template.

    Character x means a copy of the input bit. Fixed zero and one slots
    are allowed. There is no complement symbol.
    """
    layer = {("ABCD", "ABCD"): ""}
    for _ in range(11):
        nxt = {}
        for (a, b), word in layer.items():
            for c in "01x":
                key = (_advance(a, c == "1"), _advance(b, c != "0"))
                nxt.setdefault(key, word+c)
        layer = nxt
    return layer


def choose(low, high, bit):
    """Compile a conditional permutation with only positive bit copies."""
    if (low, high) not in pairs() or bit not in (0, 1):
        raise ValueError("expected two permutations of ABCD and a Boolean selector")
    return pairs()[low, high].replace("x", str(int(bit)))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("program", nargs="?", default="011010")
    cli.add_argument("--data", type=int, choices=(0, 1), default=0)
    cli.add_argument("--flag", type=int, choices=(0, 1), default=0)
    cli.add_argument("--period", default="10")
    cli.add_argument("--rounds", type=int, default=3)
    args = cli.parse_args()
    if args.rounds < 0:
        cli.error("expected nonnegative rounds")
    row = initial(args.program, args.data, args.flag, args.period)
    count = len(args.program)+args.rounds*len(args.period)
    engine, states = observe(row, count)
    print(engine, "first command sites", *pins(0))
    print("states", *states)


if __name__ == "__main__":
    main()
