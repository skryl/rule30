"""Four-tick live contacts, repeated control, and fixed-width commands."""
from __future__ import annotations

from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Packed in moving ray order. Ray i is the physical site t-i at tick t.
# Each entry gives mask, source position and truth table indexed by 2*q+v.
RECORDS = {
    "AND": (0xDF907, 7, 8),
    "NAND": (0x38FE1C, 8, 7),
    "OR": (0xEFC1C0, 5, 14),
    "NOR": (0x6FC1C0, 5, 1),
    "XOR": (0x77CC0, 5, 6),
    "XNOR": (0x37CC0, 5, 9),
}


def source(a: int, b: int) -> int:
    return 0x31C004 | a | (b << 1)


def word(op: str, value: int) -> int:
    mask, offset, _ = RECORDS[op]
    return mask | (value << offset)


def move(x: int, ticks: int) -> int:
    for _ in range(ticks):
        x ^= (x << 1) | (x << 2)
    return x


def previous(x: int, width: int, carry: int = 0) -> tuple[int, int]:
    """One exact inverse scan on a moving prefix, with terminal trit."""
    raw = 0
    for j in range(width):
        carry = ((0, 2, 2), (2, 0, 1))[(x >> j) & 1][carry]
        raw |= (carry == 2) << j
    return raw, carry


def verify_contact(x: int, width: int, j: int, value: int, override: int,
                   incoming: int, expected: int):
    z = move(x, 4)
    assert z < 1 << width
    assert (z >> j) & 1 == value
    z = (z & ~(1 << j)) | (override << j)
    for _ in range(4):
        z, q = previous(z, width)
        assert q == 0
    _, q = previous(z, width, incoming*2)
    assert q == expected*2


def check_masks():
    for a, b, v in product(range(2), repeat=3):
        verify_contact(source(a, b), 30, 4, a & b, v, 0, v)
    for op, (_, _, truth) in RECORDS.items():
        for s, q, v in product(range(2), repeat=3):
            out = (truth >> (2*q+v)) & 1
            verify_contact(word(op, s), 32, 9, s, v, q, out)


def chain(a: int, b: int, commands: list[tuple[str, int]], overrides: int = 0) -> str:
    """Read all prefix outputs using the five inverse scans proved in Lean.

    Bit zero of overrides toggles the AND contact in a copy. Bit i+1
    toggles command i's newly written latch at tick four.
    """
    x = source(a, b)
    width = 30 + 32*len(commands)
    for j, (op, s) in enumerate(commands):
        x |= word(op, s) << (30+32*j)
    z = move(x, 4)
    assert z < 1 << width
    q = (a & b) ^ (overrides & 1)
    expect = [q]
    z ^= (overrides & 1) << 4
    for j, (op, s) in enumerate(commands):
        changed = (overrides >> (j+1)) & 1
        z ^= changed << (39+32*j)
        q = (RECORDS[op][2] >> (2*q+(s ^ changed))) & 1
        expect.append(q)
    for _ in range(5):
        z, _ = previous(z, width)
    got = [(z >> i) & 1 for i in range(29, width, 32)]
    assert got == expect
    return "".join(map(str, got))


def direct(a: int, b: int, v: int, *, backend: str = "auto") -> tuple[str, list[str]]:
    """Shorter 8192-tick return of the first 31 rays, checked on a raw orbit."""
    row = Row(f"{source(a,b):031b}", start=-30)
    flip = (4, 0) if v != (a & b) else None
    name, result = sample(row, [(4, 0, 1), (8191, 8191-30, 2), (8196, 8196-30, 31)],
                          backend, flip=flip)
    z = move(source(a, b), 4) ^ (((a & b) ^ v) << 4)
    assert result == [str(a & b), str(v)*2, f"{z:031b}"]
    return name, result


if __name__ == "__main__":
    check_masks()
    print("a b  actual latch  copy latch  raw rays 30,29 at tick 8191")
    for a, b, v in product(range(2), repeat=3):
        engine, (written, later, _) = direct(a, b, v)
        print(f"{a} {b}       {written}            {v}           {later}")
    print(f"Direct Rule 30 backend {engine}")
    commands = list(zip(RECORDS, (1, 1, 0, 1, 1, 0)))
    print("Prefix results via inverse scans")
    print("original", chain(1, 1, commands))
    print("changed ", chain(1, 1, commands, overrides=0b1010001))
