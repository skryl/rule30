"""Interleave live zero-test resets with the 36 bit-controlled tables.

Z writes (count == 0) and clears the count. Other instructions use
the four-character code of bobbin_relay_rail_machine. The replay
evaluates scheduled cells by parallel inverse scans.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail import fill
from research.bobbin.relay.bobbin_relay_rail_count import load, scans
from research.bobbin.relay.bobbin_relay_rail_growth import BOOT, PULSE, Value, decode, sweep
from research.bobbin.relay.bobbin_relay_rail_machine import DEBIT, WIDTH, record

BRIDGE = 0x320C7071560FC9B460FD3
PREFIX = 37


def compile_prefix(b: int, code: list[str]) -> int:
    if b not in (0, 1):
        raise ValueError("expected an input bit")
    width = tail = 0
    for op in reversed(code):
        if op == "Z":
            inlet = BRIDGE | (fill(tail, 0) << 82)
            tail = 0x18 | (0x8458 << 6) | (load("121", inlet) << 22)
            width += 104
        else:
            tail = record(op) | (load(PULSE*31, tail) << WIDTH)
            width += WIDTH
        tail %= 1 << width
    return BOOT[b] | (tail << PREFIX)


@dataclass(frozen=True)
class Port:
    ray: int
    depth: int
    value: int

    @property
    def tick(self) -> int:
        return (1 << (self.ray-19+4750))-self.depth


def observe(raw: int, layout: str):
    """Input metadata contains only record widths, never their table choices."""
    if set(layout)-{"Z", "T"}:
        raise ValueError("use T for a table and Z for a test")
    totals = layout.count("T")*DEBIT + layout.count("Z")*4
    depth = totals+15*(len(layout)+1)
    planes = sweep((0, 0), raw, PREFIX, depth)
    pos, d = PREFIX, 0
    history: list[Value] = []
    contacts: list[Port] = []
    for j, kind in enumerate(layout+"."):
        history.append(decode(tuple(a >> d for a in planes), j))
        if kind == "Z":
            planes = sweep(planes, raw >> pos, 20, depth)
            contacts.append(Port(pos+19, d+3, (planes[1] >> (d+2)) & 1))
            planes = sweep(planes, raw >> (pos+20), 84, depth)
            pos += 104
            d += 4
        elif kind == "T":
            planes = sweep(planes, raw >> pos, WIDTH, depth)
            pos += WIDTH
            d += DEBIT
    return history, contacts


def redirect(raw: int, first: Port, last: Port, bit: int) -> int:
    """Assign one generated cell at the first date and read the later one.

    The earlier observation window must include the later ray. The clock
    in this example allows a table between successive tests.
    """
    if (bit not in (0, 1) or not first.ray < last.ray < first.ray-19+4750
            or not first.depth < last.depth <= first.ray-19+4750):
        raise ValueError("ports outside the proved diagnostic interval")
    width = last.ray+1
    x = scans(raw, width, first.depth)
    mask = 1 << first.ray
    x = (x & ~mask) | (bit << first.ray)
    return scans(x, width, last.depth-first.depth) >> last.ray


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("code", nargs="*", default=["0=1+", "Z"]*3)
    args = parser.parse_args()
    layout = "".join("Z" if op == "Z" else "T" for op in args.code)
    for b in (0, 1):
        try:
            x = compile_prefix(b, args.code)
            history, ports = observe(x, layout)
        except ValueError as exc:
            parser.error(str(exc))
        print(f"input {b}", " → ".join(f"({v.bit},{v.count})" for v in history))
        for p in ports:
            print(f"  ray {p.ray}, tick 2^{p.ray-19+4750}−{p.depth}, generated bit {p.value}")


if __name__ == "__main__":
    main()
