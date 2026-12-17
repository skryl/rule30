"""Reversible strip programs and their exact first-return maps.

The controller occupies low bits, starting at bit zero next to the
boundary. A table is the list of all outputs in increasing input order.
Depth and phase follow Rule30.TransitReturnExact. Tables compiled here
are for free controls.
"""

from __future__ import annotations

from collections.abc import Sequence
from functools import cache

from research.transit.taps.transit_taps import ADVANCE, BLOCKED, CLEAR, ONE

Table = tuple[int, ...]


def _width(table: Sequence[int]) -> int:
    length = len(table)
    if not length or length & (length - 1):
        raise ValueError("table size must be a positive power of two")
    if set(table) != set(range(length)):
        raise ValueError("expected a permutation")
    return length.bit_length() - 1


def _compose(first: Table, second: Table) -> Table:
    return tuple(second[y] for y in first)


def _inverse(table: Table) -> Table:
    result = [0] * len(table)
    for x, y in enumerate(table):
        result[y] = x
    return tuple(result)


def _parts(table: Table, bit: int) -> tuple[int, Table, Table]:
    """Return the root flip, a section, and the round trip via both sections."""
    root = table[0] & 1
    if any((x ^ y) & 1 != root for x, y in enumerate(table)):
        raise ValueError("root action depends on other inputs")
    first = tuple(y >> 1 for y in table[bit::2])
    second = tuple(y >> 1 for y in table[1 - bit::2])
    return root, first, _compose(first, second)


def _combine(root: int, bit: int, first: Table, both: Table) -> Table:
    second = _compose(_inverse(first), both)
    children = (second, first) if bit else (first, second)
    return tuple((children[x & 1][x >> 1] << 1) | ((x ^ root) & 1)
                 for x in range(2 * len(first)))


# The right factor is still present as a code even when the root cannot flip.
_LEFT = (CLEAR, CLEAR, ONE)
_RIGHT = (ONE, BLOCKED, BLOCKED)


@cache
def size(n: int, phase: int = CLEAR) -> int:
    """Independent bits coding all width-n tables in this return profile."""
    if n < 0 or phase not in (CLEAR, ONE, BLOCKED):
        raise ValueError("invalid width or phase")
    if not n:
        return 0
    return (int(phase != BLOCKED) + size(n - 1, _LEFT[phase])
            + size(n - 1, _RIGHT[phase]))


def decode(n: int, code: int, phase: int = CLEAR, start: int = 0) -> Table:
    """Decode in the factor order determined by a chosen starting tape."""
    if not 0 <= code < 1 << size(n, phase) or not 0 <= start < 1 << n:
        raise ValueError("code or starting value outside its width")
    if not n:
        return (0,)
    root = 0 if phase == BLOCKED else code & 1
    code >>= phase != BLOCKED
    count = size(n - 1, _LEFT[phase])
    first = decode(n - 1, code % (1 << count), _LEFT[phase], start >> 1)
    both = decode(n - 1, code >> count, _RIGHT[phase], start >> 1)
    return _combine(root, start & 1, first, both)


def encode(table: Sequence[int], phase: int = CLEAR, start: int = 0) -> int:
    """Test membership and encode the table using the indicated starting tape."""
    n = _width(table)
    if not 0 <= start < 1 << n or phase not in (CLEAR, ONE, BLOCKED):
        raise ValueError("invalid starting value or phase")
    if not n:
        return 0
    root, first, both = _parts(tuple(table), start & 1)
    if phase == BLOCKED and root:
        raise ValueError("flip at a blocked node")
    a = encode(first, _LEFT[phase], start >> 1)
    b = encode(both, _RIGHT[phase], start >> 1)
    return root | ((a | (b << size(n - 1, _LEFT[phase]))) << (phase != BLOCKED))


def readback(table: Sequence[int], n: int, start: int) -> tuple[int, int, Table]:
    """Return pass count, phase, and register map at the controller's first return."""
    if not 0 <= n <= _width(table) or not 0 <= start < 1 << n:
        raise ValueError("invalid controller width or state")
    encode(table)
    action = tuple(table)
    count, phase = 1, CLEAR
    for _ in range(n):
        root, first, both = _parts(action, start & 1)
        action = both if root else first
        phase = ADVANCE[phase][root]
        count <<= root
        start >>= 1
    return count, phase, action


def extend(controller: Sequence[int], start: int, register: Sequence[int]) -> Table:
    """Retain every controller transition. Prescribe one orbit's register action.

    Raise ValueError when the requested register action is impossible with
    this controller at zero clock residue. Other orbits may change register
    contents. Their controller states always follow the given table.
    """
    n, m = _width(controller), _width(register)
    _, phase, _ = readback(controller, n, start)
    encode(register, phase)

    def build(c: Table, x: int) -> Table:
        if len(c) == 1:
            return tuple(register)
        root, first, both = _parts(c, x & 1)

        def pad(a: Table) -> Table:
            return tuple(y + high * len(a) for high in range(1 << m) for y in a)

        if root:
            first, both = pad(first), build(both, x >> 1)
        else:
            first, both = build(first, x >> 1), pad(both)
        return _combine(root, x & 1, first, both)

    return build(tuple(controller), start)


def pin_conflict(layout: str) -> tuple[int, tuple[int, ...]] | None:
    """Find an explicit conflicting product gate, or certify a full layout.

    Read the string from the boundary. A one denotes an independent raw
    input. A zero is padding. The product toggle at the returned target
    and the identity cannot both be implemented at a common time.
    """
    if set(layout) - {"0", "1"}:
        raise ValueError("use a binary string, boundary first")
    phase, left = CLEAR, 0
    for i, c in enumerate(layout):
        bit = int(c)
        if phase == BLOCKED and bit:
            return i, (left,) + tuple(range(left + 1, i, 2))
        if phase == CLEAR and bit:
            left = i
        phase = ADVANCE[phase][bit]
    return None


def sparse(layout: str, code: int) -> Table:
    """Place a triangular logical table into raw cells and hold padding fixed.

    The toggle at the j-th data bit uses the next 2**j code bits as a
    truth table indexed by the values of the preceding data bits.
    """
    if set(layout) - {"0", "1"}:
        raise ValueError("use a binary string, boundary first")
    cells = [j for j, value in enumerate(layout) if value == "1"]
    if not 0 <= code < 1 << ((1 << len(cells)) - 1):
        raise ValueError("logical program exceeds its width")
    result = []
    for x in range(1 << len(layout)):
        address, y = 0, x
        for j, cell in enumerate(cells):
            entry = (1 << j) - 1 + address
            y ^= ((code >> entry) & 1) << cell
            address |= ((x >> cell) & 1) << j
        result.append(y)
    return tuple(result)


if __name__ == "__main__":
    for pattern in ("111", "11011", "1101011", "110011"):
        print(pattern, pin_conflict(pattern) or "all triangular tables")
    controller = (1, 2, 3, 0)
    table = extend(controller, 0, (2, 3, 0, 1))
    passes, phase, operation = readback(table, 2, 0)
    print("Controller", controller, "table", table)
    print("Passes", passes, "phase", phase, "register action", operation)
