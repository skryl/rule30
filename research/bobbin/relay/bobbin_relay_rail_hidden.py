"""A common register conceals one operand for later unedited use."""
from __future__ import annotations

from itertools import product

from research.bobbin.relay.bobbin_relay_rail import (
    INSTRUCTION, LIMIT, REGISTER, compile_prefix, fill, move,
)
from research.bobbin.relay.bobbin_relay_rail_reenter import GATE, WIRE, scans
from research.bobbin.relay.bobbin_relay_rail_stack import extract


def attach(mask: int, x: int) -> int:
    return mask | (fill(fill(fill(x, 0), 1), 2) << 36)


def hidden(y: int, z: int, *, replace: int | None = None):
    """Every state is the entire 144-ray prefix on the corresponding return."""
    w = attach(INSTRUCTION | 4, move(compile_prefix(str(z)), 2))
    initial = REGISTER[WIRE[2+y]] | (attach(GATE, w) << 36)
    x = scans(initial, 3, 144)
    assert extract(x, 40) == (1, y, 0)
    v = y if replace is None else replace
    x ^= (y ^ v) << 41
    assert move(x, 1) >> 42 & 1 == 1
    x = scans(x, 3, 144)
    common = x >> 72
    assert common & LIMIT == REGISTER[0]
    x = scans(x, 2, 144)
    assert x >> 110 & 1 == z
    x = scans(x, 3, 144)
    gates = tuple(x >> i & 1 for i in (118, 110, 113))
    assert gates == (v & z, v ^ z, 1 - (v | z))
    return common, gates


def main():
    for y, z in product(range(2), repeat=2):
        w, outputs = hidden(y, z)
        print(f"y={y} z={z}  intermediate {w:018x}  AND XOR NOR {outputs}")


if __name__ == "__main__":
    main()
