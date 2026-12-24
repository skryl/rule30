"""One fixed multiplier with varying physical signs.

The native replay compares a short prefix of two different periodic
stocks. The arithmetic helpers here only check proof constants. The
infinite sequence theorem is in ChargedDualRead.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual import replay


def table(flip):
    return ((3, int(flip)), (3, int(not flip)))


def model(i, length):
    if min(i, length) < 0:
        raise ValueError("nonnegative integer and length required")
    for _ in range(length):
        q, r = divmod(i, 2)
        yield i, 1-r
        i = 3*q+1-r


def mirror(i, *, backend="auto"):
    records = [replay(5, table(b), i, backend=backend) for b in (False, True)]
    (_, x), (_, y) = records
    if x.low != y.low or x.opcode != y.opcode or x.sign == y.sign:
        raise ValueError("pulse timings or complementary sign missed")
    return records


if __name__ == "__main__":
    print(mirror(0))
