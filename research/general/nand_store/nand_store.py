"""Replay and edit the recurrent NAND store. Bits are low site first."""
from __future__ import annotations

import argparse
from dataclasses import dataclass


def evolve(row: int, ticks: int) -> int:
    """Return the same strip in coordinates moving right one site per tick."""
    if row < 0 or ticks < 0:
        raise ValueError("row and ticks must be nonnegative")
    for _ in range(ticks):
        row ^= (row >> 1) | (row >> 2)
    return row


def encode(word: str, initial: int = 1) -> int:
    """Solve the six setup equations for each gate, right to left.

    The data bit never enters the compiler. In the moving frame the
    output of each cell equals its initial bit XOR a function of cells
    strictly to its right, so testing a zero suffices to set each bit.
    """
    if initial not in (0, 1) or set(word) - set("01"):
        raise ValueError("expected bits")
    row = 0
    for i, bit in enumerate(word):
        setup = 8 + 16 * int(bit)
        for offset in reversed(range(6)):
            row <<= 1
            row |= (evolve(row, 3 * i) ^ (setup >> offset)) & 1
    return row | (initial << (6 * len(word)))


def sites(row: int, m: int) -> str:
    """Physical order, from site -6m to zero."""
    return f"{row:0{6*m+1}b}"[::-1]


@dataclass(frozen=True)
class Reading:
    index: int
    tick: int
    site: int
    operand: int
    command: int
    result: int


def trace(row: int, m: int) -> list[Reading]:
    """Read the actual windows of one pass and check the NAND updates."""
    if not 0 <= row < 2 << (6 * m):
        raise ValueError("strip width")
    readings = []
    for i in range(m):
        shift = 6 * (m - i - 1)
        gate = (row >> shift) & 127
        command = (gate >> 4) & 1
        operand = gate >> 6
        if gate != 8 + 16 * command + 64 * operand:
            raise ValueError(f"invalid setup at gate {i}")
        row = evolve(row, 3)
        result = (row >> shift) & 1
        if result != 1 - (operand & command):
            raise AssertionError("incorrect NAND")
        readings.append(Reading(i, 3*i, -3*i, operand, command, result))
    return readings


def fast_period(row: int, max_power: int = 20) -> int | None:
    """Find a short return time by checking successive powers of two."""
    t = 1
    current = evolve(row, 1)
    while t <= 1 << max_power:
        if row == current:
            return t
        if t == 1 << max_power:
            break
        current = evolve(current, t)
        t *= 2
    return None


def restore(y: int, ticks: int, width: int) -> int:
    """Undo ticks on a blank-right strip. This skips whole return periods."""
    for _ in range(ticks):
        x = 0
        for k in reversed(range(width)):
            x <<= 1
            x |= ((y >> k) ^ ((x >> 1) | (x >> 2))) & 1
        y = x
    return y


def write(row: int, m: int, index: int, bit: int, *, replay: bool = False) -> int:
    """Change the command at its physical use and return to launch phase.

    For large strips use inverse dynamics on the edited row to skip the
    wait for recurrence. With replay=True every tick of a shared short
    return is simulated, with a limit of 2**20 ticks.
    """
    if not 0 <= index < m or bit not in (0, 1):
        raise ValueError("invalid address or bit")
    t = 3 * index
    mask = 1 << (6 * (m - index) - 2)
    at_gate = evolve(row, t)
    edited = (at_gate & ~mask) | bit * mask
    if not replay:
        return restore(edited, t, 6*m+1)
    p, q = fast_period(row), fast_period(edited)
    if p is None or q is None:
        raise ValueError("long return time, omit --replay to skip whole periods")
    bound = max(p, q)
    while bound < t:
        bound *= 2
    return evolve(edited, bound - t)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="one command bit per gate, in time order")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    parser.add_argument("--write", nargs=2, type=int, action="append", default=[],
                        metavar=("INDEX", "BIT"), help="diagnostic one-site edit")
    parser.add_argument("--replay", action="store_true", help="step through short returns")
    args = parser.parse_args()
    m = len(args.word)
    row = encode(args.word, args.initial)
    print("Initial row", sites(row, m))
    for index, bit in args.write:
        row = write(row, m, index, bit, replay=args.replay)
        print(f"After setting address {index} to {bit}", sites(row, m))
    print("Gate  Tick  Site  Operand  Command  Result")
    for r in trace(row, m):
        print(f"{r.index:4}  {r.tick:4}  {r.site:4}  {r.operand:7}  {r.command:7}  {r.result:6}")
    print(f"Uniform return period 2^{6*m}")
    if args.replay:
        p = fast_period(row)
        print("Checked strip period", p if p else "exceeds replay limit")


if __name__ == "__main__":
    main()
