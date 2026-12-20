"""A signed counter with a live control bit and a fresh literal per instruction.

Every instruction has two independent tables indexed by (old control, input)
in 00,01,10,11 order. Charge digits 0/1/2 mean subtract/hold/add. Next bits
give the new control. The theorem covers executions with no underflow.
"""
from argparse import ArgumentParser
from collections.abc import Hashable, Mapping, Sequence
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD
from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic import TILES, tiles
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_meter import record
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

BURY = "0200000"
WRITE = ("10100000", "1200000")
OLDER = "200100110210212111111120000"
PAIR = "221210220010211202121121010110111001000000111121011111110112110000000112110000"
PROJECT = (
    "00012201000010",
    "00010101220000",
    "000101201010000",
    "000102101010000",
    "0001220120000",
    "000101020100010",
    "00010120120000",
    "000101012010000",
    "000122220000",
    "0001010101010000",
    "000120101010000",
    "0001012220000",
    "010201001000010",
    "000101010120000",
    "00020102100010",
    "00010122010000",
)
WIDTH = 5308
TICKS = 3636


@dataclass(frozen=True)
class Inst:
    key: Hashable
    charge: str
    next_bit: str

    def __post_init__(self):
        if len(self.charge) != 4 or set(self.charge) - set("012"):
            raise ValueError("expected 4 charge digits in 012")
        if len(self.next_bit) != 4 or set(self.next_bit) - set("01"):
            raise ValueError("expected 4 next bits")

    def update(self, count, control, data):
        j = 2*control + data
        new_count = count + int(self.charge[j]) - 1
        if new_count < 0:
            raise ValueError("underflow")
        return new_count, int(self.next_bit[j])


Program = Sequence[Inst]
Assignment = Mapping[Hashable, bool]


@lru_cache(maxsize=128)
def instruction(charge: str, next_bit: str, data: int = 0) -> str:
    # Meter spins (a,b) to (b,!a), so postcompose its inverse.
    column = int("".join(next_bit[i] for i in (2, 0, 3, 1)), 2)
    return (tiles("0"*60 + BURY + WRITE[data] + OLDER + PAIR)
            + record("R" + charge, fields=TILES[:2]) + tiles(PROJECT[column]))


def time(p: Program) -> int:
    return TICKS*len(p)+13


def offset(p: Program) -> int:
    return 1672*len(p)+13


def site(p: Program, j: int) -> int:
    return offset(p) - WIDTH*j - 1001


def template(p: Program, start: int) -> Row:
    """All-zero inputs. The final A plate is invariant under all Q pulses."""
    if start not in (0, 1):
        raise ValueError("expected control bit")
    raw = (f"{HEAD[start]:016b}"[::-1]
           + "".join(instruction(c.charge, c.next_bit) for c in p) + TILES[0][:11])
    if len(raw) != 27 + WIDTH*len(p):
        raise ValueError("unexpected instruction width")
    x = int(raw[::-1], 2)
    for _ in range(2):
        x ^= (x << 1) | (x << 2)
    return Row(f"{x % (1 << len(raw)):0{len(raw)}b}", -time(p))


def seed(p: Program, data: Assignment, start: int = 0) -> Row:
    bits = list(template(p, start).data)
    for j, op in enumerate(p):
        bits[time(p)+site(p, j)] = "1" if data[op.key] else "0"
    return Row("".join(bits), -time(p))


def states(p: Program, data: Assignment, start: int = 0):
    count, control = 0, start
    yield count, control
    for op in p:
        count, control = op.update(count, control, data[op.key])
        yield count, control


def read(row: Row, length: int, *, backend="auto") -> tuple[str, str]:
    """Fixed spacetime samples, identical across data and instruction tables."""
    shift = 1672*length+13
    probes = [(TICKS*j+2269, shift-1672*j-957, 1) for j in range(length)]
    probes.append((TICKS*length+13, 0, 1))
    engine, values = sample(row, probes, backend)
    return engine, "".join(values)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1001")
    parser.add_argument("--start", type=int, choices=(0, 1), default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(args.bits) != 4 or set(args.bits) - set("01"):
        parser.error("expected four input bits")
    data = {i: c=="1" for i, c in enumerate(args.bits)}
    p = [Inst(i, charge, nxt) for i, (charge, nxt) in enumerate((
        ("2222", "0110"), ("1110", "0110"), ("1221", "0001"), ("1111", "1100")))]
    expected = list(states(p, data, args.start))
    row = seed(p, data, args.start)
    engine, actual = read(row, len(p), backend=args.backend)
    assert actual == "".join(str(int(c == 0)) for c, _ in expected)
    print(f"{engine}  {len(row.data)} sites  {time(p)} ticks")
    for i, ((c, b), flag) in enumerate(zip(expected, actual, strict=True)):
        print(f"cut {i}  model count {c}, control {b}  raw zero {flag}")


if __name__ == "__main__":
    main()
