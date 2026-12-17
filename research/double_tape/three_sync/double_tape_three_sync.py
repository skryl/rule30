"""All-tick detection of the synchronized stationary trit."""

from typing import Sequence

from research.double_tape.three.double_tape_three import CODE, LEAD, PERIOD, RAW, install, tape
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row

CYCLE = 8*PERIOD
LIBRARY = (1449, 1179, 1140, 1303, 1060, 972, 1359, 1089, 1059, 990, 1366, 1093, 1161,
           1457, 1184, 1080, 1350, 993, 792, 1092, 1365, 1053, 1082, 1352, 1134,
           1182, 1455)


def opcode(table: Sequence[int]) -> tuple[int, ...]:
    if len(table) != 3 or any(t not in (0, 1, 2) for t in table):
        raise ValueError("expected three trits")
    a, b, c = table
    word = LIBRARY[9*a + 3*b + c]
    return tuple(word // 3**i % 3 for i in reversed(range(8)))


def patch(program: Sequence[Sequence[int]], q: int, backend: str = "auto", *,
          left: str = "0", right: str = "0") -> Row:
    """Supply two lookahead keys for the final delimiter."""
    keys = tuple(k for table in program for k in opcode(table)) + (0, 1)
    return install(tape(keys, backend), q, left, right)


def detector(z: int) -> str:
    if z not in (0, 1, 2):
        raise ValueError("expected a trit")
    width = 2 + 10*z
    return "0" + LEAD + f"{CODE[0]:026b}"[::-1] + f"{RAW[z]:0{width}b}"[::-1]


def hits(x: Row, z: int, ticks: int) -> list[int]:
    """Test the entire stationary detector on every tick, including endpoints."""
    if ticks < 0:
        raise ValueError("negative horizon")
    word = detector(z)
    target = int(word[::-1], 2)
    mask = (1 << len(word))-1
    data = int(cone(x, -407-ticks, -407+len(word)+ticks)[::-1], 2)
    result = []
    for t in range(ticks+1):
        if data >> (ticks-t) & mask == target:
            result.append(t)
        data ^= data >> 1 | data >> 2
    return result
