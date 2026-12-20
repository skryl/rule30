"""Generate the checked fixed addresses for the signed two-bit counter."""

from functools import lru_cache


def _strip(b, q, d):
    """Left-moving cells known under every eastern continuation."""
    x, width = (3 if b else 110), 8
    for i, steps in enumerate((56, 200, 4096)):
        if i:
            x |= (q if i == 1 else d) << width
            width += 1
        for j in range(steps):
            width += (x >> (width-1)) & 1
            y = (x << 2) | (0, 1, 1, 0)[j % 4]
            x = (y ^ (y >> 1 | y >> 2)) % (1 << width)
    if width < 2141:
        raise AssertionError("insufficient settling time")
    return x % (1 << 2141)


@lru_cache(maxsize=1)
def certificate():
    states = [(b, q, d) for b in range(2) for q in range(2) for d in range(2)]
    traces = {state: _strip(*state) for state in states}
    sites = {}
    for j in range(512, 2141):
        table = 0
        for (b, q, d), row in traces.items():
            table |= (row >> j & 1) << (4*b+2*(d == b)+q)
        sites.setdefault(table, j)
    if len(sites) != 256:
        raise AssertionError("incomplete address bank")
    return traces, tuple(sites[i] for i in range(256))


def address(table):
    if table not in range(256):
        raise ValueError("a three-input truth table must be in 0..255")
    return 15+certificate()[1][table]


def lean():
    traces, sites = certificate()
    print("def body : Bool → Bool → Bool → Nat")
    for state, row in traces.items():
        print("  | "+", ".join(("false", "true")[a] for a in state)+f" => 0x{row:x}")
    packed = sum(i << (12*j) for j, i in enumerate(sites))
    print(f"\ndef addresses : Nat := 0x{packed:x}")


if __name__ == "__main__":
    lean()
