"""Compile and replay all 36 one-bit counter tables on one Rule 30 orbit.

Each word has the form '0+1-'. The first pair gives the new bit and
signed count change when the old bit is zero. The second pair handles
one. Use '=' to keep the count. A decrement needs a positive counter.

Only the launch runs by ordinary forward ticks. The remaining readouts
use vertical inverse scans, skipping exponential gaps between dates.
"""

import argparse
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_shadow import move
from research.bobbin.relay.bobbin_relay_rail import fill
from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_growth import (
    CONDITIONAL, HEADER, Value, decode, sweep, tile,
)

WIDTH = 4585
DEBIT = 465
PAIR = (tile(11) << 833) | (tile(13) << 875)
TOGGLE = int(
    "1B3C9361171E0C28BC88D37F4B2C3203D6E20B00A4C3B061525C7FCA769601DE27AB6CF280F57679"
    "26C22E3B06145E4469AFE96586407ABB3CBDDBEE1D0890498A34D7F4B00EF13D40C45F0A92E3FE53"
    "B4B1469B68F7679407AB6CF2F76FB8760C292E3B0615171DF", 16) | PAIR
HOLD = int(
    "1B3C9361171E0C28BC88D37F4B2C3203D6E20B00A4C3B061525C7FCA7696204D7F4B1469B68F7679"
    "26C22E3B061525C7FCA769601DE27ABB3C9361171D830A2F2234D7F4B2C3203D5B882C0292E3B061"
    "525C7830A92E3A1120931469A9944CF9407AB7105805261DF", 16) | PAIR
WRITE_ONE = int(
    "1B3C9361171E0C28BC88D37F4B2C3203D6E20B00A4B8EC1854971FF29DA58A34D4CA267CA03D5B67"
    "9407AEA6F061525C7FCA769628D35FD2C677E3FD6D9E501EBA9BC1854971D830A8B8FF94ED2C469B"
    "68F767901EBA9BC18525C6A06FE98CEFC7FAE1F2F76FB8760", 16) | PAIR
WRITE_ZERO = int(
    "1B3C9361171E0C28BC88D37F4B2C3203D6E20B00A4C3A1120931469AFE9628D36D1EECF280F50311"
    "7C2A4B8EC1854971A81BFA58A34DB47BB3CA03D5B6797BB7DC3B061525C6A06FE9628D35FD2C469B"
    "68F767901EBA9BC18525C6A06FE98CEFC7FAE1F2F76FB8760", 16) | PAIR


def record(table: str) -> int:
    """Compile four conditional tests and one final write, low ray first."""
    if len(table) != 4 or set(table[::2]) - set("01") or set(table[1::2]) - set("-=+"):
        raise ValueError(f"invalid table {table!r}")
    op = {"00": WRITE_ZERO, "01": HOLD, "10": TOGGLE, "11": WRITE_ONE}
    blocks = [
        CONDITIONAL if k <= "-=+".index(effect) else TOGGLE
        for k in (1, 2) for effect in table[1::2]
    ]
    blocks.append(op[table[::2]])
    return sum(w << (917*i) for i, w in enumerate(blocks))


def seed(b: int, code: list[str]) -> int:
    """Initial rays [0, 44 + WIDTH*len(code)). No result bits are supplied."""
    if b not in (0, 1):
        raise ValueError("expected one bit")
    book = sum(record(t) << (WIDTH*i) for i, t in enumerate(code))
    origin = HEADER[b] | (fill(book, 0) << 44)
    return scans(origin, 44 + WIDTH*len(code), 2)


@dataclass(frozen=True)
class Contact:
    step: int
    value: Value
    zero: int
    inverted_bit: int

    @property
    def ray(self) -> int:
        return 43 + WIDTH*self.step

    def tick(self, r: int) -> int:
        return 2 + (1 << (self.ray+501)) - (1 + DEBIT*self.step + r)


def observe(initial: int, orders: int) -> list[Contact]:
    """Read a finite initial ray prefix without access to the source tables."""
    if orders < 0:
        raise ValueError("negative order count")
    origin = move(initial, 2)
    depth = 1 + DEBIT*orders + 15*(orders+1)
    planes = sweep((0, 0), origin, 44, depth)
    history = []
    for j in range(orders+1):
        offset = 1 + DEBIT*j
        raw = tuple(p >> offset for p in planes)
        try:
            value = decode(raw, j)
        except ValueError as exc:
            raise ValueError(f"missing counter at step {j}, check for decrement at zero") from exc
        history.append(Contact(j, value, raw[1] & 1, (raw[1] >> (15*value.count+14)) & 1))
        if j < orders:
            planes = sweep(planes, origin >> (44 + WIDTH*j), WIDTH, depth)
    return history


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("code", nargs="*", default=["0+1=", "1=0+", "0-1+", "1+1="])
    args = parser.parse_args()
    for b in (0, 1):
        try:
            history = observe(seed(b, args.code), len(args.code))
        except ValueError as exc:
            parser.error(str(exc))
        print(f"input {b}")
        print("step   next   bit    count   zero    ray")
        for h, table in zip(history, [*args.code, "----"], strict=True):
            print(f"{h.step:4}   {table}   {h.value.bit:3}   {h.value.count:6}   {h.zero:4}   {h.ray:4}")


if __name__ == "__main__":
    main()
