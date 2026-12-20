"""Replay the five-state Rule 30 register and regenerate its S5 certificate."""
from __future__ import annotations

import argparse
from itertools import permutations, product

from research.bobbin.relay.bobbin_relay_shadow import move, previous
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row

PERMS = ((2, 3, 4, 1, 0), (1, 0, 4, 2, 3))
REDIRECT = (1, 4, 3, 2, 1)
SIGNALS = ((0, 0, 2), (0, 2, 0), (2, 0, 2), (2, 1, 2), (2, 2, 1))
REGISTER = (0x1801E03B2, 0x1801E03C4, 0x17FC72E90, 0x17FC7304E, 0x1801DF41F)
INSTRUCTION = 0xE8652CA63
LIMIT = (1 << 36) - 1
STATES = tuple(range(5))
MONITOR = (4, 15, 16)
SHORT = (0, 1, 4)


def code(state: int, bit: int) -> int:
    return 0x1801DF5FB if state == 4 and bit else REGISTER[state]


def certificate() -> list[int]:
    """Shortest words sorted by permutation in lexicographic order.

    All entries are packed low-bit first with a final high delimiter.
    """
    active = {STATES: 1}
    words = dict(active)
    for length in range(1, 9):
        active = {
            tuple(mapping[i] for i in prior): (w ^ (1 << (length-1))) |
            (b << (length-1)) | (1 << length)
            for b, mapping in enumerate(PERMS) for prior, w in active.items()
        }
        for perm, word in active.items():
            words.setdefault(perm, word)
    return [words[p] for p in permutations(STATES)]


def unpack(n: int) -> str:
    return bin(n)[3:][::-1]


def fill(x: int, q: int) -> int:
    """Inverse of a scan with incoming trit q."""
    y = move(x, 1)
    if q:
        y ^= 1
    if q == 2 and not x & 1:
        y ^= 2
    return y


def compile_prefix(bits: str) -> int:
    if set(bits) - set("01"):
        raise ValueError("expected binary instructions")
    x = 0
    for i, b in enumerate(reversed(bits)):
        x = fill(fill(fill(x, 0), 1), 2) & ((1 << (36*i))-1)
        x = (x << 36) | INSTRUCTION | (int(b) << 2)
    return x


def sweep(x: int, width: int, qs=(0, 0, 0)):
    terminal = []
    for q in qs:
        x, end = previous(x, width, q)
        terminal.append(end)
    return x, tuple(terminal)


def check_tables():
    for a, b in product(STATES, range(2)):
        x, end = sweep(INSTRUCTION | (b << 2), 36, SIGNALS[a])
        c = PERMS[b][a]
        assert x == code(c, b) and end == (2, 1, 0)
        for q in product(range(3), repeat=3):
            assert sweep(x, 36, q)[1] == SIGNALS[c]
            assert sweep(x ^ (1 << 16), 36, q)[1] == SIGNALS[REDIRECT[c]]


def trace(a: int, bits: str, *, flip: int | None = None,
          control: int | None = None) -> list[int]:
    """Full prefix via equivalent inverse scans, with optional diagnostic flips."""
    x = REGISTER[a] | (compile_prefix(bits) << 36)
    states = [a]
    for j, b in enumerate(map(int, bits)):
        n = 36*j
        assert (x >> (n+38)) & 1 == b
        if j == flip:
            x ^= 1 << (n+16)
            a = REDIRECT[a]
        if j == control:
            x ^= 1 << (n+38)
            b ^= 1
        x, _ = sweep(x, 36*(len(bits)+1))
        a = PERMS[b][a]
        assert (x >> (n+36)) & LIMIT == code(a, b)
        states.append(a)
    return states


def extract(word: int, offsets: tuple[int, ...]) -> str:
    return "".join(str((word >> i) & 1) for i in offsets)


def direct(*, flip: str = "none", long: bool = False, backend: str = "auto"):
    """Two ordinary forward returns with an eight-site initialization.

    Short runs use a separate compact readout on the generated word.
    Both schedules are direct finite checks and use smaller dates than Lean.
    """
    if long:
        head, a, bits, period, offsets = 0x31, 1, "01", 1 << 22, MONITOR
    else:
        head, a, bits, period, offsets = 0x57, 4, "00", 1 << 16, SHORT
    assert sweep(head, 8)[1] == SIGNALS[a]
    x = head | (compile_prefix(bits) << 8)
    row = Row(f"{x:080b}", start=-79)
    t = period-3
    edit = {"none": None, "state": (t, t-8-16), "instruction": (t, t-8-38)}[flip]
    windows = [(tick, tick-n-i, 1) for tick, n in ((t, 8), (2*t, 44)) for i in offsets]
    name, raw = sample(row, windows, backend, flip=edit)
    lookup = {extract(code(c, 0), offsets): c for c in STATES}
    result = tuple(lookup["".join(raw[i:i+3])] for i in (0, 3))
    expected = trace(a, bits, flip=1 if flip == "state" else None,
                     control=1 if flip == "instruction" else None)
    assert result == tuple(expected[1:]), (flip, result, expected)
    return name, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast for the direct replay")
    check_tables()
    words = certificate()
    print("S5 certificate by lexicographic rank")
    for i in range(0, len(words), 12):
        print(", ".join(map(str, words[i:i+12])))
    for mode in ("none", "state", "instruction"):
        name, states = direct(flip=mode, long=args.long)
        print(f"{name}  flip={mode:<11}  {states}")


if __name__ == "__main__":
    main()
