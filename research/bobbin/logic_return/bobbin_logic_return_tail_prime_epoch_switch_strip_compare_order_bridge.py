"""Transmit a computed comparison through a periodic corridor to a new program."""

from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_latch as latch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


order = latch.order


@dataclass(frozen=True)
class Station:
    cells: tuple
    bit: int
    padding: int = 0

    def __post_init__(self):
        if self.padding < 0 or self.bit not in (0, 1):
            raise ValueError("expected nonnegative padding and a single bit")

    @property
    def port(self):
        code = order.complete(self.cells)
        return 61 + sum(len(c.digits()) for c in code), 16 + 2*len(code)


def link(time, pos, padding):
    loops = 14*(padding+1+(14+15*time+pos)//112)+(4*time) % 14
    return time+5*loops, 2*time-pos+8*loops, loops


def wall(i):
    return int(order.WALL[(-i) % 14])


@lru_cache(maxsize=256)
def terminal(t, i):
    if i <= -14:
        return wall(i+8*t)
    if t == 0:
        return int(order.LEAD[-i])
    return terminal(t-1, i-2) ^ (terminal(t-1, i-1) | terminal(t-1, i))


def history(time, gap, loops):
    # The two boundary cells prior to contact. No program or input needed.
    for t in range(time):
        j = 10*t-gap
        yield wall(j+1), wall(j+2)
    for t in range(5*loops-1):
        m, r = divmod(t, 5)
        j = 2*t-8*loops-2*m
        yield terminal(r, j+1), terminal(r, j+2)
    yield 0, 0


def inverse(pairs, final):
    """Recover each initial site by a packed suffix XOR of its east neighbours."""
    time = len(pairs)
    high = 1 << time
    a, b = (int("".join(str(bit) for bit in column), 2)
            for column in zip(*pairs[::-1]))
    steps = [1 << i for i in range(time.bit_length())]
    earlier = bytearray()
    for f in final:
        c = a | b
        if f == "1":
            c |= high
        for j in steps:
            c ^= c >> j
        earlier.append(48 + (c & 1))
        a, b = c & (high-1), a
    return earlier.decode()


def west(station, pairs, backend):
    landing = latch.layout(station.cells, 0, station.bit, backend)
    width = 14*((14 + 15*(len(pairs)+station.port[0]) + 13)//14)
    tape = landing.data[:-2][::-1]
    tape += order.WALL*((width-len(tape))//14 + 2)
    data = inverse(pairs, tape)
    if data[width:] != order.WALL*2:
        raise AssertionError("incorrect western phase")
    return data[:width][::-1]


def layout(source, q, stations, backend="auto"):
    row = latch.layout(source.cells, q, source.bit, backend)
    time, pos = source.port
    records = []
    for station in stations:
        t, gap, loops = link(time, pos, station.padding)
        pairs = tuple(history(time, gap, loops))
        record = t, gap, pairs
        records.append(record)
        script = west(station, pairs, backend)
        if row.start + gap < 1:
            raise AssertionError("truncated source")
        east = (order.WALL*((gap+row.start-1)//14))[::-1]+row.data
        if len(east) != len(row.data) + gap + row.start-1:
            raise AssertionError("misaligned gap")
        row = Row(script+east, 1-len(script), left=order.WALL)
        dt, dj = station.port
        time, pos = t+dt, 2*t+dj
    return row, records


def replay(source, q, stations, backend="auto"):
    row, records = layout(source, q, stations, backend)
    checks = []
    events = []
    offset = sum(record[1] for record in records)
    t = j = 0
    for i, station in enumerate((source, *stations)):
        if i:
            t, gap, pairs = records[i-1]
            offset -= gap
            j = 2*t
            for k, (a, b) in enumerate(pairs):
                checks.append(((k, offset+k+1, 2), f"{a}{b}"))
            checks.append(((t, offset+t+1, 2), f"{q}1"))
        for c in order.complete(station.cells):
            checks.append(((t, offset+j-t+1, 2), f"{q}1"))
            for op in c.digits():
                checks.append(((t, offset+j-t-1, 2), f"{int(op):02b}"))
                t += 1
            j += 2
            q = c.reference(q)
        checks.append(((t, offset+j-t+1, 2), f"{q}1"))
        t += 61
        j += 16
        site = offset+j-t
        s = station.bit
        checks.append(((t, site+1, 2), f"{q}1"))
        checks.append(((t, site+14, 4), f"0{1-q}{s}1"))
        checks.append(((t+1, site+15, 3), f"{(1-q)|s}{q}{1-s}"))
        checks.append(((t+2, site+16, 1), str(q ^ s)))
        checks.append(((t+5, site+13, 1), str(q ^ s)))
        events.append((t, site+1, q, s, q ^ s))
        if i < len(records):
            end, _, _ = records[i]
            for m in range((end-t)//5+1):
                checks.append(((t+5*m, site+1-3*m, 2), f"{q ^ (m % 2)}1"))
    checks.sort()
    name, obs = sample(row, [w for w, _ in checks], backend)
    for (window, expected), actual in zip(checks, obs, strict=True):
        if actual != expected:
            raise AssertionError((window, expected, actual))
    return name, row, tuple(events)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a, b in ((2, 1), (1, 2)):
        first = Station((order.compare(a, b),), 0)
        second = Station((order.write(2, 1, 1),), 1, 3)
        engine, x, events = replay(first, 0, [second], args.backend)
        print(f"{engine} A={a} B={b} patch={len(x.data)} "
              f"ports={events} launch={link(*first.port, 3)}")
