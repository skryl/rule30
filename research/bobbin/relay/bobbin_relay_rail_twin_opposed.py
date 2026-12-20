"""Run a front clear selected by the opposite endpoint on an untouched orbit.

The short and long gates use orbit_fast when available. The countdown
mode evaluates its exponentially late samples by inverse sweeps.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_fifteen import cross
from research.bobbin.relay.bobbin_relay_rail_twin_guard import GUARDS, MINUS
from research.bobbin.relay.bobbin_relay_rail_twin_joint import trits
from research.bobbin.relay.bobbin_relay_rail_twin_stage import (
    H, HEAD, PULSE, _prepare, program,
)
from research.bobbin.relay.bobbin_relay_shadow import move
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

KEEP = 0x30B0D7684D7F4B1469AFE96586407AB6CF24D845C760
BRIDGE = int(
    "30b0d7684d6d2c03bc4f5767926c22e3c18517911a6fe96586407adc416014987422412"
    "6204d4ca267ca03d5b882c02930e844824c409afe9633bf1feb87cbddbee1df", 16)
DRAIN = 0xC2C35DA135B4B00EF13D5B6797BB7DC3BF8545C7422412633BF1FEB87CBDDBEE1DF
MARKS = ("222120202", "0202221200212")
DOWN = GUARDS[0] | (MINUS << 195)


def _retime(raw: int, width: int, depth: int) -> int:
    """Compute all scan depths in parallel using one bit per depth."""
    if depth == 0:
        return raw
    planes = (0, 0)
    output = bytearray((width+7)//8)
    for i, byte in enumerate(raw.to_bytes(len(output), "little")):
        x = 0
        for j in range(min(8, width-8*i)):
            planes = cross(*planes, (byte >> j) & 1, depth)
            x |= (planes[1] >> (depth-1)) << j
        output[i] = x
    return int.from_bytes(output, "little")


def _build(a: int, b: int, k: int, m: int, trim: int, mode: str) -> Row:
    stock, size = program(k, m)
    cut = H+size
    head = move(HEAD ^ (a << 28) ^ (b << 11), 13) % (1 << H)
    raw = _retime(head | (stock << H), cut, 15*trim+(0 if mode == "drain" else 2))
    if mode == "drain":
        return Row(f"{raw:0{cut}b}", 1, f"{DRAIN:0268b}"[::-1])
    if mode == "bridge":
        raw |= _prepare(PULSE[:2], KEEP | (BRIDGE << 174), 708) << cut
        tail = _prepare(PULSE[:2], DRAIN, 268)
        return Row(f"{raw:0{cut+708}b}", -707, f"{tail:0268b}"[::-1])
    if mode not in ("keep", "long"):
        raise ValueError("expected keep, long, bridge or drain")
    word, width = (KEEP, 174) if mode == "keep" else (MINUS, 713)
    raw |= _prepare(PULSE[:2], word, width) << cut
    tail = _prepare(PULSE[:2], DOWN, 908)
    return Row(f"{raw:0{cut+width}b}", 1-width, f"{tail:0908b}"[::-1])


def launch(a: int, b: int, k: int, m=0, r=0, *, mode="keep") -> Row:
    """Use the same inverse depth for either value of each reference pin."""
    if a not in (0, 1) or b not in (0, 1) or min(k, m, r) < 0 or r > m:
        raise ValueError("expected two bits, nonnegative lengths, and r <= m")
    return _build(a, b, k, m, 22*k+10+30*r, mode)


def grid(n: int, i: int, j: int, *, mode="keep") -> Row:
    """On a chosen square use one common inverse depth for every operand pair."""
    if min(n, i, j) < 0 or max(i, j) > n:
        raise ValueError("expected 0 <= i,j <= n")
    return _build(0, 0, 15*i+53*(n-j), 11*(n-i)+44*j, 1496*n+10, mode)


@dataclass(frozen=True)
class Gate:
    contact: str
    plate: int
    front: int
    rear: int | None
    marker: str | None


def _rear(frame: int, width: int, limit: int, marks: tuple[str, ...]) -> tuple[int, str]:
    code = trits(frame, width, 15*limit+max(map(len, marks)))
    offset = 0
    while code.startswith(PULSE, offset):
        offset += 15
    for mark in marks:
        if offset <= 15*limit and code.startswith(mark, offset):
            return offset//15, mark
    raise ValueError("rear marker missing or observation limit too small")


def gate(row: Row, front_limit: int, rear_limit: int, *, flip=False, backend="auto"):
    """Read the two contacts, plate, forward pulses and retained rear marker.

    A diagnostic intervention toggles site 2 just after tick 2 is sampled.
    Only the long plate has a certified one-cell intervention theorem.
    """
    width = 1-row.start
    if width not in (174, 713) or min(front_limit, rear_limit) < 0:
        raise ValueError("expected a gate row and nonnegative limits")
    if flip and width != 713:
        raise ValueError("the one-cell diagnostic is for the long plate")
    t = 122 if width == 174 else 512
    site = t+1-width
    windows = [(0, 1, 1), (1, 2, 1), (2, 3-width, width)]
    if width == 174:
        windows.append((t, site, len(row.data)))
    windows.extend((t+15*k, site+15*k, 1) for k in range(front_limit+1))
    engine, values = sample(row, windows, backend, flip=(2, 2) if flip else None)
    before, contact, plate, *readings = values
    rear = mark = None
    if width == 174:
        frame = int(readings.pop(0), 2)
        rear, mark = _rear(frame, len(row.data), rear_limit, MARKS)
    front = "".join(readings).find("0")
    if front == -1:
        raise ValueError("front marker beyond observation limit")
    return engine, Gate(before+contact+plate[-1], int(plate, 2), front, rear, mark)


def alarms(row: Row, length: int, *, flip=False, backend="auto") -> tuple[str, str]:
    """Raw highs from attempted decrements. Stop interpreting at the first high."""
    if row.start != -712 or length < 1:
        raise ValueError("expected a long plate and a positive sample count")
    windows = [(515+1275*k, -202-541*k, 1) for k in range(length)]
    engine, raw = sample(row, windows, backend, flip=(2, 2) if flip else None)
    return engine, "".join(raw)


def drain(row: Row, rounds: int) -> str:
    """Read the scheduled zero contacts by bit-parallel inverse evolution.

    Returns 0 on continuing rounds and 1 at exhaustion. The proof only
    fixes observations up to the first 1.
    """
    if row.start != 1 or rounds < 1:
        raise ValueError("expected a drain row and a positive sample count")
    depth = 45*(rounds-1)+2
    planes = (0, 0)
    for bit in reversed(row.data):
        planes = cross(*planes, int(bit), depth)
    result = []
    for k in range(rounds):
        high = (planes[1] >> (45*k)) & 1
        prior = (planes[1] >> (45*k+1)) & 1
        for j, bit in enumerate(row.left):
            planes = cross(*planes, int(bit), depth)
            if j == 0 and (not prior or ((planes[1] >> (45*k)) & 1) == high):
                raise ValueError("invalid control pair")
        result.append(str(high))
        if high:
            break
    return "".join(result)


def bridge(row: Row, rounds: int, backend="auto") -> tuple[str, str, str]:
    """Read both tracks on one orbit. The early echo is sampled directly.

    For the other track, sample the actual prefix at tick 122, verify
    the raw words it contains, then compute the late countdown contacts.
    """
    if row.start != -707 or rounds < 1:
        raise ValueError("expected a bridge row and a positive sample count")
    prefix = len(row.data)
    windows = [(122, -585-268*rounds, prefix+268*rounds)]
    windows.extend((482+180*r, -225-88*r, 1) for r in range(rounds))
    engine, (frame, *echo) = sample(row, windows, backend)
    segment = f"{DRAIN:0268b}"
    if frame[:-prefix] != segment*rounds:
        raise ValueError("missing countdown records")
    return engine, "".join(echo), drain(Row(frame[-prefix:], 1, segment[::-1]), rounds)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-k", type=int, default=1)
    args = parser.parse_args()
    print("a b   gate   front   rear    next rear marker   echo   bridge countdown   runner")
    for a in (0, 1):
        for b in (0, 1):
            engine, result = gate(launch(a, b, args.k), 154*args.k+67, args.k+10)
            _, echo, signal = bridge(launch(a, b, args.k, mode="bridge"), b*args.k+14)
            print(f"{a} {b}    {result.contact}    {result.front:4}    {result.rear:3}"
                  f"    {result.marker:<15}    {echo[:3]}    {signal}   {engine}")


if __name__ == "__main__":
    main()
