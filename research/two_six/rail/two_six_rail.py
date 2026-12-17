"""Right-edge program recovery and sparse checks on the two-counter orbit.

The invariant lane and the live ray log share a single Rule 30 patch.
A window starts at the rightmost one and reads toward the left. It can
stop anywhere. No elapsed time, full support width or input is required.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit, extend, marker
from research.two_ray.overview.two_ray_stored import decode
from research.two_six.overview.two_six import initial, select
from research.two_six.log.two_six_log import DEFAULT_RAYS, LimitError, Stream, _room, bits, encode, parse
from research.two_six.pilot.two_six_pilot import Pilot, cone


def lane(word, max_rays=DEFAULT_RAYS):
    """Write the key and a final one under ten fixed reference cells."""
    data = [1]+[0]*9
    high = marker.column(9)
    second = marker.column(8)
    for b in (*word, 1):
        for _ in range(3):
            _room(high[0].bit_length(), max_rays)
            col = extend(high, second, 0)
            if col[0] > high[0]:
                data.append(0)
                second, high = high, col
            else:
                data.append(b)
                second, high = high, (col[0], col[1] ^ (((1 << col[0])-1) if b else 0))
                break
        else:
            raise AssertionError("three consecutive doublings")
    data.extend([0]*(10+3*(len(word)+1)-len(data)))
    return Row("".join(map(str, reversed(data))), 15-len(data))


def install(table, state, max_rays=DEFAULT_RAYS):
    """Prepare the invariant source, then find the first raw match."""
    key = encode(table, initial(table, state))
    _room(len(key), max_rays)
    row = lane(key, max_rays)
    return row, Orbit(int(row.data, 2)).phase(key)


def window(orbit, t, length):
    """Right-to-left moving window. Uses only physical values at tick t."""
    if t < 0 or length < 0:
        raise ValueError("negative tick or length")
    if not length:
        return ""
    if orbit.seed is None:
        raise ValueError("need a physical seed to produce a window")
    value = advance(orbit.seed, t, (1 << length)-1)
    return format(value, f"0{length}b")[::-1]


class LaneReader:
    """Read from the observed row by successive period tests and corrections."""

    def __init__(self, v, max_rays=DEFAULT_RAYS):
        if len(v) < 10 or not binary(v) or v[0] != "1":
            raise ValueError("missing reference head")
        self.orbit = Orbit.projected(len(v), lambda j: int(v[j]) if j < len(v) else 1)
        self.limit = (len(v)-10)//3
        self.max_rays = max_rays
        self.position = 10
        self.period = 64
        self.bits = []
        # The six reference coordinates are those of the marker orbit.
        self.time = 0
        for i in range(6):
            if self.orbit.bit(self.time, marker.distance(i)):
                self.time += 1 << i
        self.latest = self.time

    def bit(self):
        if len(self.bits) >= self.limit:
            raise ValueError("truncated invariant lane")
        for _ in range(2):
            _room(self.period.bit_length(), self.max_rays)
            self.latest = max(self.latest, self.time+self.period)
            bit = self.orbit.bit(self.time, self.position)
            if self.orbit.bit(self.time+self.period, self.position) == bit:
                break
            if bit:
                self.time += self.period
            self.position += 1
            self.period *= 2
        b = self.orbit.bit(self.time, self.position)
        self.position += 1
        self.bits.append(b)
        return b

    def recover(self):
        """Stop once the pilot grammar has supplied the complete source."""
        if self.bits:
            raise ValueError("reader has already consumed some bits")
        while not self.bit():
            pass
        size = len(self.bits)
        offset = size*(2+2*size)
        while len(self.bits) < offset:
            self.bit()
        table = decode(tuple(self.bits))
        ds = []
        while True:
            d = sum(self.bit() << j for j in range(3))
            if d == 7:
                break
            ds.append(d)
        records = parse(ds, size)
        if len(records) != 1 or encode(table, records[0]) != tuple(self.bits):
            raise ValueError("malformed source")
        return Pilot(table, offset, records[0])

    def inspect(self):
        p, offset, root = self.recover()

        def at(i):
            j = offset+3*i
            _room(j+3, self.max_rays)
            return sum(self.orbit.digit(0, j+b) << b for b in range(3))

        return cone(p, root, at, self.orbit.width, stop_at_halt=True)


def observe(v, max_rays=DEFAULT_RAYS):
    try:
        return LaneReader(v, max_rays).inspect() is not None
    except LimitError:
        raise
    except ValueError:
        return False


class Display(NamedTuple):
    time: int
    destination: int
    start: int
    letters: tuple
    period: int


def announce(s, t):
    """First aligned display of the next label, without any arithmetic digits."""
    p, offset = s.header(t)
    ds = s.payload(t, offset)
    pc, digits = parse(ds, len(p))[-1]
    q, _ = select(p, pc, digits[0])
    display = (6,)*(q+1)+((7,) if q < len(p)-1 else ())
    start = offset+3*len(ds)
    target = bits(display)
    _room(start+len(target), s.max_rays)
    for j, bit in enumerate(target, start):
        if s.orbit.digit(t, j) != bit:
            t += 1 << j
    return Display(t, q, start, display, 1 << (start+len(target)))


class Checkpoint(NamedTuple):
    time: int
    state: State
    width: int
    period: int
    demand: tuple | None


def replay(table, state, steps, max_rays=DEFAULT_RAYS):
    """Run the six-response writer and check the right-edge signal."""
    if steps < 0:
        raise ValueError("negative step count")
    row, t = install(table, state, max_rays)
    s = Stream(row, max_rays=max_rays)
    start = initial(table, state)
    key = encode(table, start)
    for n in range(steps+1):
        p, offset = s.header(t)
        ds = s.payload(t, offset)
        active = parse(ds, len(p))[-1]
        value = sum(d*6**i for i, d in enumerate(active.digits))
        if tuple(table) != p or active.pc != state.pc or value != (1 << state.x)*3**state.y:
            raise AssertionError(("active", t, active, state))
        bits = offset+3*(len(ds)+1)
        width = 1+max(9+3*len(key), n, s.orbit.distance(bits-1))
        # Query a finite moving prefix. Never measure the opposite edge.
        v = window(s.orbit, t, width)
        if LaneReader(v, max_rays).recover() != (tuple(table), offset, start):
            raise AssertionError(("pilot", t, state))
        demand = LaneReader(v, max_rays).inspect()
        if (demand is not None) != (table[state.pc][0] == "halt"):
            raise AssertionError(("cone", t, state, demand))
        yield Checkpoint(t, state, width, 1 << bits, demand)
        if n == steps or demand is not None:
            break
        state = state.step(table)
        if table[state.pc][0] == "halt":
            show = announce(s, t)
            width = 1+max(9+3*len(key), n+1, s.orbit.distance(show.period.bit_length()-2))
            v = window(s.orbit, show.time, width)
            demand = LaneReader(v, max_rays).inspect()
            if show.destination != state.pc or demand is None:
                raise AssertionError(("display", show, state))
            yield Checkpoint(show.time, state, width, show.period, demand)
            return
        t = s.dispatch(t)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--operation", default="halt",
                        choices=("incX", "incY", "decX", "decY", "halt"))
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    parser.add_argument("--display", action="store_true",
                        help="stop as soon as the first branch label appears")
    args = parser.parse_args()
    op = args.operation
    if op == "halt":
        p = (("halt",),)
    elif op.startswith("inc"):
        p = ((op, 0),)
    else:
        p = ((op, 0, 1), ("halt",))
    c = State(0, args.x, args.y)
    if args.display:
        row, t = install(p, c, args.max_rays)
        s = Stream(row, max_rays=args.max_rays)
        display = announce(s, t)
        width = 1+max(9+3*len(encode(p, initial(p, c))),
                      s.orbit.distance(display.period.bit_length()-2))
        v = window(s.orbit, display.time, width)
        print("boot", t, display)
        print("width", width, "accepted", observe(v, args.max_rays))
    else:
        for checkpoint in replay(p, c, 1, max_rays=args.max_rays):
            print(checkpoint)


if __name__ == "__main__":
    main()
