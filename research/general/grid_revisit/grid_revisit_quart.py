"""A two-bit register, a population pulse and a shared return at site zero."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit.grid_revisit_station import DATA, _flight, home, turn
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


ENTRY = (0, 3, 4, 5)
LAND = (3, 6, 4, 1, 0)
DIRECT = (0, 1, 2, 6, 4, 7, 5, 3)
FIELD = 0x1FB5724747294FD1CA53F47294FD1CA53F47294FD1CA53F47294FD1CA53F4
FACE = 0x12A4CC0D1C84936339758D905D093942FC29A0F72482EEA25A600726E22C810EA1D857
TRACK = 0xCCCDB98036656C03330E63B36366598ECCDB966CDB0E56C33983396363999999B359999999998E60CCCD8E666CD660DB980E58D56363
TONE = tuple((TRACK >> (2 * t)) & 3 for t in range(217))


@dataclass(frozen=True)
class Job:
    word: str
    floor: int = 0
    table: tuple[int, ...] = (0, 1, 2, 3, 0)

    def __post_init__(self):
        binary(self.word)
        if len(self.table) != 5 or any(i not in range(4) for i in self.table):
            raise ValueError("expected five register values 0 through 3")
        if not 0 <= self.floor <= len(self.word) + 3:
            raise ValueError("floor outside count range")

    @property
    def cut(self):
        return 714 * len(self.word) + 17 * self.floor

    @property
    def port(self):
        return -844 - 828 * len(self.word) + self.cut

    @property
    def length(self):
        return 5813 - self.port

    @property
    def duration(self):
        return 79956 + 1854 * len(self.word) - 153 * self.floor

    @property
    def data(self):
        return "".join(DATA[int(bit)] for bit in self.word[::-1])

    def measured(self, s):
        d = s + self.word.count("1") - self.floor
        if d < 0:
            raise ValueError("count with incoming register must reach the floor")
        return min(4, d)


def _job(a, y, backend, values=ENTRY, extra=0):
    """Route the population to the chosen Holly code and return position."""
    table = [0] * 8
    for code, result in zip(LAND, a.table, strict=True):
        table[code] = values[result]
    y = _flight(a.length + extra, table, y, backend)
    y = home.preload(y, 217, TONE, backend) + home.word(FACE, 278)
    return _launch(a, y, backend)


def _launch(a, y, backend):
    if a.cut:
        y = home.preload(y, a.cut, turn.IDLE, backend)
    y += a.data
    y = home.preload(y, 187, turn.IDLE, backend) + home.word(FIELD, 241)
    y = home.preload(y, 640, (0,), backend)
    y = home.load(home.SEND, y + "0" * 1280, backend)
    return y


@lru_cache(maxsize=8)
def tape(jobs, backend="auto"):
    """Compile packets, clock phases and tables without consulting the register."""
    y = ""
    for a in reversed(jobs):
        size = len(y)
        y = _job(a, y, backend)
        if len(y) - size != a.duration:
            raise AssertionError("bad installation length")
    return y


def _raw(s):
    return home.word(2877 + 2*(s >> 1) + 64*(s & 1), 12)


@lru_cache(maxsize=4)
def _prepare(jobs, backend):
    table = tuple(ENTRY[DIRECT.index(i) % 4] for i in range(8))
    return home.load((327684,) * 12, _flight(5752, table, tape(jobs, backend), backend), backend)


def install(jobs, initial, backend="auto", right="0", *, pins=False):
    if initial not in range(4):
        raise ValueError("initial state must be 0 through 3")
    if pins:
        y = _prepare(tuple(jobs), backend)
        return Row(y + _raw(initial), 72 - len(y), right=right)
    y = tape(tuple(jobs), backend)
    return Row(y + home.packet(ENTRY[initial]), -len(y), right=right)


def replay(jobs, initial=0, *, backend="auto", right="0", pins=False):
    jobs = tuple(jobs)
    row = install(jobs, initial, backend, right, pins=pins)
    windows, expected, visits = [], [], []

    def observe(t, i, value):
        windows.append((t, i, len(value)))
        expected.append(value)

    t, s = 0, initial
    if pins:
        observe(0, 72, _raw(s))
        observe(156, 0, home.packet(DIRECT[s]))
        t = 69693
    for a in jobs:
        observe(t, 0, home.packet(ENTRY[s]))
        visits.append((t, s))
        observe(t + 965, -1031, home.word(FIELD, 241))
        if a.word:
            observe(t + 1152, -844 - len(a.data), a.data)
        arrival = t + 1152 + 17*s
        if 17*s <= a.cut:
            observe(arrival, -844 + 17*s, home.word(0xad4, 13))
        d = a.measured(s)
        contact = t + 1152 + a.cut
        observe(contact, a.port - 278, home.word(FACE, 278))
        if 17*s > a.cut:
            observe(arrival, -844 + 17*s, home.word(0xad4, 13))
        if d < 4:
            observe(contact + 17*d, a.port + 17*d, home.word(0xad4, 13))
        observe(contact + 217, a.port - 61, home.packet(LAND[d]))
        s = a.table[d]
        t += a.duration
    observe(t, 0, home.packet(ENTRY[s]))
    visits.append((t, s))
    engine, raw = sample(row, windows, backend)
    for window, actual, reference in zip(windows, raw, expected, strict=True):
        if actual != reference:
            raise AssertionError((window, actual[:50], reference[:50]))
    return engine, tuple(visits)


def _parse(text):
    table, k, bits = text.split("/")
    return Job(bits, int(k), tuple(map(int, table)))


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("jobs", nargs="+", type=_parse, metavar="TABLE/K/BITS")
    args.add_argument("--initial", type=int, default=0)
    args.add_argument("--pins", action="store_true", help="set only sites 73 and 78 initially")
    app = args.parse_args()
    engine, visits = replay(app.jobs, app.initial, pins=app.pins)
    print(engine)
    for t, s in visits:
        print(f"tick {t} sites 4,7 = {s:02b}")


if __name__ == "__main__":
    main()
