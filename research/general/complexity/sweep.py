"""One counter suffices to scan a layered deterministic branching program.

This driver supplies the zero trigger in software. The arithmetic uses the
existing signed instruction tables. A physical trigger is proved at width
three. Width-dependent triggers and independent pins remain open in general.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow import Inst


@dataclass(frozen=True)
class Branch:
    key: int
    low: int
    high: int


ON = Inst(None, "1122", "0011")
PAD = Inst(None, "1111", "0011")
DEBIT = Inst(None, "0000", "0000")


def code(width: int, index: int, a: Branch):
    """Emit two possible recharge amounts with one variable input site."""
    if not all(0 <= x < width for x in (index, a.low, a.high)) or a.key < 0:
        raise ValueError("invalid address or input index")
    base = width - index + min(a.low, a.high)
    gap = abs(a.low - a.high)
    select = Inst(a.key, "1111", "0001" if a.low <= a.high else "0010")
    return [ON]*base + [select] + [ON]*gap + [PAD]*(2*width-base-gap) + [DEBIT]


def visit(count, block, data):
    """Apply the abstract zero test and the physical instruction semantics."""
    if count < 0:
        raise ValueError("negative countdown")
    flag = int(count == 0)
    for op in block:
        count, flag = op.update(count, flag, False if op.key is None else data[op.key])
    assert not flag
    return count


def trace(layers, data, start=0):
    """Yield counts at every vertex, including skipped vertices."""
    if not layers or not 0 <= start < len(layers[0]):
        raise ValueError("empty program or invalid start")
    n = len(layers[0])
    count = start
    for layer in layers:
        if len(layer) != n:
            raise ValueError("all layers must have the same positive width")
        for j, a in enumerate(layer):
            if a.key >= len(data):
                raise ValueError("missing input")
            count = visit(count, code(n, j, a), data)
            assert 0 <= count < 2*n
            yield count


# All three cases of a live state can merge at the final layer.
DEMO = (
    (Branch(0, 1, 2), Branch(2, 0, 1), Branch(1, 0, 2)),
    (Branch(2, 0, 2), Branch(1, 2, 1), Branch(1, 1, 2)),
    (Branch(0, 1, 0), Branch(2, 0, 1), Branch(2, 1, 0)),
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.parse_args()
    print("Abstract zero test and exact signed-counter instructions")
    for bits in product(range(2), repeat=3):
        counts = list(trace(DEMO, bits))
        steps = ["".join(map(str, counts[j:j+3])) for j in range(0, 9, 3)]
        print("".join(map(str, bits)), *steps, "accept" if counts[-1] == 0 else "reject")


if __name__ == "__main__":
    main()
