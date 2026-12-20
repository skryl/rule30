"""One unedited Rule 30 orbit stores two bits and releases them in FIFO order.

The initial template has exactly two variable cells. Both written records
produce the same visible marker and credit. Read plates are constant.
"""
from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD
from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic import tiles
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PINS = (-883, -1007)
OUTPUT = ((1132, -521, 1), (2032, -829, 1))
EARLY = "200100110210212111111120000"
LATE = "120220210102022211110110021011012022111101111110102010000"
WRITE = ("10100000", "1200000")


def _aligned(a: int, b: int) -> str:
    raw = (f"{HEAD[0]:016b}"[::-1]
           + tiles("0" * 60 + WRITE[a] + WRITE[b] + EARLY + LATE))
    x = int(raw[::-1], 2)
    for _ in range(2):
        x ^= (x << 1) | (x << 2)
    return f"{x % (1 << len(raw)):0{len(raw)}b}"


TEMPLATE = _aligned(0, 0)


def seed(bits: str) -> Row:
    if len(binary(bits)) != 2:
        raise ValueError("expected two bits")
    data = list(TEMPLATE)
    for site, v in zip(PINS, bits, strict=True):
        data[2861 + site] = v
    return Row("".join(data), -2861)


def read(row: Row, *, backend="auto") -> tuple[str, str]:
    engine, cells = sample(row, list(OUTPUT), backend)
    return engine, "".join(cells)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits", nargs="?", default="10")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    row = seed(args.bits)
    engine, result = read(row, backend=args.backend)
    assert result == args.bits
    print(f"{engine}  {len(row.data)} sites  inputs {PINS}")
    for (tick, site, _), value in zip(OUTPUT, result, strict=True):
        print(f"site {site} at t={tick} gives {value}")


if __name__ == "__main__":
    main()
