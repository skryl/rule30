"""Two independent one-cell controls on a single untouched Rule 30 orbit.

The ordinary forward runner samples the complete front, two adjacent
output bits and a NAND cell. A bit-parallel inverse sweep locates the
other boundary, whose exact forward observation date is exponential.
"""

from dataclasses import dataclass
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_count import previous_mask
from research.bobbin.relay.bobbin_relay_rail_growth import MARK, PULSE, sweep
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


BASE = 0xECDB5FFF1C76AD
DISPATCH = "21202022102"
PLATE = int(
    "18586BB426B69601DE27ABB3C9361171E0C28BC88D37F4B2C3203D6E20B00A4C3A1120931026A65133E5"
    "27A8188BE15171FF29DA588D36D1EECF203D7537830A4B8D40DFD319DF8FF5C3E5EEDF70EFE161AED09A"
    "FE9628D35FD319DF8FF5B882C0292E3B0614971FF29DA588D36D1EECF203D7537830A4B8D40DFD319DF8"
    "FF5C3E501EBA9BC18525C7FCA7696234D4CA267CBDDBEE1DFC2C35DA135B4B00EF13D5D9E407A8188BE1"
    "525C760C2930EFE15171FF29DA58A34D7F4C409AFE96234D4CA267CA4F503117C2A2E3FE53B4B11A6DA3"
    "DD9E407AEA6F0614971A81BFA633BF1FEB87CBDDBEE1DF", 16)
WIDTH = 1861
CUT = 56 + WIDTH
RAY = CUT - 1


def prepare(word: int) -> int:
    """Load the stock so it has value word at tick eleven.

    Two leading rays encode the incoming carry for each inverse scan.
    """
    for trit in DISPATCH:
        start = (0, 3, 2)[int(trit)]
        word = previous_mask((word << 2) | start, WIDTH+2) >> 2
    return word


def launch(a: int, b: int) -> Row:
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    head = BASE ^ (a << 38) ^ (b << 41)
    return Row(f"{head | (prepare(PLATE) << 56):0{CUT}b}", -RAY)


def trits(row: int, cut: int, depth: int) -> str:
    opened, hot = sweep((0, 0), row, cut, depth)
    return "".join(str(((opened >> i) & 1) + ((hot >> i) & 1)) for i in range(depth))


def boundary(trace: str, pulse: str, marker: str) -> int:
    """Detect the first mismatch and check the complete following marker."""
    k = 0
    while trace.startswith(pulse, k):
        k += len(pulse)
    if not trace.startswith(marker, k):
        raise ValueError("missing boundary")
    return k // len(pulse)


@dataclass(frozen=True)
class Run:
    front: int
    rear: int
    first: int
    adjacent: str
    second: int
    nand: int


def replay(row: Row, backend="auto") -> tuple[str, Run]:
    """Read the physical trajectory without access to the requested operands."""
    windows = [(11, 11-RAY, CUT)]
    windows += [(t, t-RAY, 2) for t in range(11, 1287)]
    windows += [(1510, -388, 2), (1525, -391, 1), (1526, -390, 1)]
    engine, raw = sample(row, windows, backend)
    frame = int(raw[0], 2)
    if frame >> 56 != PLATE:
        raise ValueError("plate missing at tick eleven")
    front = "".join("2" if s[0] == "1" else s[1] for s in raw[1:-3])
    rear = trits(frame, CUT, 210)
    return engine, Run(
        boundary(front, PULSE[::-1], "0"),
        boundary(rear, PULSE, MARK),
        int(raw[1+1260][0]), raw[-3], int(raw[-2]), int(raw[-1]),
    )


def main():
    print("a b    front   rear    tick 1271   1510   1525    NAND 1526    runner")
    for a, b in product((0, 1), repeat=2):
        engine, r = replay(launch(a, b))
        print(f"{a} {b}    {r.front:5}   {r.rear:4}    {r.first:9}   {r.adjacent:>4}"
              f"   {r.second:4}    {r.nand:9}    {engine}")


if __name__ == "__main__":
    main()
