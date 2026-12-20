"""One raw copy per truth table entry, with literal copies of the address.

The first character of the table is the answer at address zero. Address
bits are written most significant first. The row template is computed
once per arity. Loading is a sequence of direct bit assignments.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_write import CODE, HEAD, SLOT, field
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def _fast(d):
    return f"{CODE[d]:034b}"[::-1] + field("101010000")


def _slow(d):
    return field("1") + f"{CODE[d]:034b}"[::-1] + field("11010010000")


# Templates below assume every variable is zero. Bits run east to west.
CHECK = (_fast(0) + _slow(1) + _fast(0), _fast(0) + _slow(1) + _fast(1))
PIN = (215, 427)
RESET = SLOT[1] + _slow(0)
START = f"{HEAD[1]:016b}"[::-1] + SLOT[0]
Q = "200212201220"


@dataclass(frozen=True)
class Layout:
    k: int
    template: bytes
    pins: tuple[int, ...]
    copies: tuple[tuple[int, ...], ...]

    @property
    def boundary(self):
        return len(self.template) - 1

    @property
    def time(self):
        return (396*self.k + 660)*(1 << self.k) + 85

    @property
    def output(self):
        return self.time - self.boundary

    @property
    def pitch(self):
        return 2*self.time + 1

    def row(self, table: str, address: str):
        """Fill only raw sites. All other cells are independent of both inputs."""
        if len(address) != self.k or len(table) != len(self.pins) or set(table + address) - {"0", "1"}:
            raise ValueError("expected k binary address bits and 2**k table bits")
        x = bytearray(self.template)
        for i, bit in zip(self.pins, table.encode(), strict=True):
            x[i] = bit
        for group, bit in zip(self.copies, address.encode(), strict=True):
            for i in group:
                x[i] = bit
        return Row(x[::-1].decode(), -self.boundary)

    def atlas(self, tables, address, ring=False):
        """Place independent cones side by side, one output row for the list."""
        data = "".join(self.row(table, address).data.ljust(self.pitch, "0") for table in tables)
        if not data:
            raise ValueError("empty list of tables")
        return Row(data, 0, data[::-1], data) if ring else Row(data)

    def read(self, tables, address, *, ring=False, backend="auto"):
        tables = tuple(tables)
        x = self.atlas(tables, address, ring)
        return sample(x, [(self.time, self.time + j*self.pitch, 1)
                          for j in range(len(tables))], backend)


@lru_cache(maxsize=4)
def layout(k: int) -> Layout:
    """Generate a zero-valued template without using any query or table data."""
    if k < 0:
        raise ValueError("negative arity")
    width = 588*k + 972
    data = [START]
    pins = []
    copies = [[] for _ in range(k)]
    for i in range(1 << k):
        start = 168 + width*i
        data.append(CHECK[1])
        pins.append(start + PIN[1])
        for j in range(k):
            target = (i >> (k-1-j)) & 1
            data.append(CHECK[target])
            copies[j].append(start + 588*(j+1) + PIN[target])
        data.append(RESET)
    stock = "".join(data) + "0"
    # The first phase of Q has five nonzero trits in eight ticks.
    v = int(stock[::-1], 2)
    for _ in range(8):
        v ^= (v << 1) | (v << 2)
    template = f"{v:0{len(stock)}b}"[::-1][:len(stock)].encode()
    result = Layout(k, template, tuple(pins), tuple(map(tuple, copies)))
    if result.boundary != 168 + width*(1 << k) or template[-1:] != b"1":
        raise AssertionError("bad geometry or output phase")
    if any(template[r] != ord("0") for group in [pins, *copies] for r in group):
        raise AssertionError("nonzero template input")
    return result


def phase(invert: bool):
    """Boundary pairs seen by the receiver, independent of all inputs."""
    right = int(not invert)
    clock = ""
    for trit in Q[8:] + Q[:8]:
        clock += str(right + 2*(trit == "2"))
        right ^= trit != "0"
    return clock


@lru_cache(maxsize=2)
def receiver(k: int):
    from research.general.lamp_stop import borrow_dock as dock
    from research.hidden_tile.restart.hidden_tile_restart import _inverse
    d = layout(k).time
    return _inverse(dock.terminal(d).data, d, (phase(True)*(d//12 + 1))[:d])


def alarm(table: str, address: str):
    """Install the stationary version with the standard 193-cell detector."""
    from research.general.lamp_stop import borrow_dock as dock
    plan = layout(len(address))
    x = plan.row(table, address)
    return Row(receiver(plan.k) + "0" + x.data[1:], dock.limit(plan.time), "01")


def replay(table: str, address: str, *, stationary=False, backend="auto"):
    m = layout(len(address))
    if not stationary:
        engine, (out,) = sample(m.row(table, address), [(m.time, m.output, 1)], backend)
        return engine, m.time, m.output, out
    from research.general.lamp_stop import borrow_dock as dock
    d = m.time
    t = dock.date(d)
    x = alarm(table, address)
    engine, (contact, word) = sample(x, [(d, dock.port(d), 1), (t, dock.SITE, len(dock.MARKER))], backend)
    out = str(int(word == dock.MARKER))
    if out == contact:
        raise AssertionError("expected an inverted contact at the station")
    return engine, t, dock.SITE, out


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("table", help="binary answers in increasing address order")
    p.add_argument("address", help="binary, most significant bit first")
    p.add_argument("--stationary", action="store_true", help="replay the fixed detector at its scheduled tick")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    engine, tick, site, value = replay(a.table, a.address, stationary=a.stationary, backend=a.backend)
    print(f"{engine}  tick {tick}  site {site}  answer {value}")


if __name__ == "__main__":
    main()
