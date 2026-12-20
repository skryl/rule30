"""Recurrent population tests with a raw register at site zero.

For k <= population(w), add the preceding state after a programmable unary
gate. Test whether the resulting count exceeds k. Return the answer or its
complement to the original site, with the remaining instructions intact.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS
from research.hidden_tile.holly_home import hidden_tile_holly_home as home
from research.hidden_tile.turn import hidden_tile_turn as turn


ADAPTER = home.word(25849, 16)
TONES = tuple((205 >> (2 * t)) & 3 for t in range(5))
DATA = tuple(block[:828] for block in BLOCKS)


@dataclass(frozen=True)
class Job:
    word: str
    floor: int = 0
    op: str = "I"
    invert: bool = False

    def __post_init__(self):
        binary(self.word)
        if self.op not in turn.COMMANDS or not 0 <= self.floor <= len(self.word):
            raise ValueError("expected one of I, N, 0, 1 and a floor in 0..length")

    @property
    def cut(self):
        return 714 * len(self.word) + 17 * self.floor + 9

    @property
    def port(self):
        return -68 - 828 * len(self.word) + self.cut

    @property
    def length(self):
        return 5763 - self.port

    @property
    def duration(self):
        return 70320 + 1854 * len(self.word) - 153 * self.floor

    @property
    def data(self):
        return "".join(DATA[int(bit)] for bit in self.word[::-1])


def equality(bits, expected, passed="I", failed=0):
    """Apply 'passed' when the requested count matches, else reset to 'failed'.

    Only individual comparisons of two padded bits enter the installer.
    """
    binary(bits)
    if expected < 0 or passed not in turn.COMMANDS or failed not in (0, 1):
        raise ValueError("invalid equality instruction")
    padded = bits + "1" * len(bits) + "0" * (2 * expected)
    encoded = "".join("1" if a == b else "0" for a in padded for b in padded)
    invert = not failed
    keep, negate = turn.COMMANDS[passed]
    op = next(key for key, pair in turn.COMMANDS.items() if pair == (keep, negate ^ invert))
    return Job(encoded, 2 * (len(bits) + expected)**2, op, invert)


def _east(n, invert, future, backend):
    """Holly flight with the displacement chosen for this instruction."""
    table = tuple(0 if (i == 5) ^ invert else 2 for i in range(8))
    return _flight(n, table, future, backend)


def _flight(n, table, future, backend):
    f = tuple(table[home.ARRIVE.index(i)] for i in range(8))
    commands = home.LAND + tuple(q for qs, _ in home.compile_table(f) for q in qs)
    target = home.load(commands, future, backend)
    y = home.preload(target, 314, home.clock(), backend)
    distance = 407 + 9 * n
    rim = tuple(home.stock(73 + 11*t - distance - 2)
                + 2 * home.stock(73 + 11*t - distance - 1) for t in range(101))
    y = home.preload(y + home.word(home.FACE, 426)[:424], 351 + 10*n, rim, backend)
    plate = "".join(str(home.stock(73 + i)) for i in range(-distance - 2, -29))
    y = home.preload(y + plate + home.word(home.PATCH, 29), 640, (0,), backend)
    return home.load(home.SEND, y + "0"*1280, backend)


@lru_cache(maxsize=8)
def tape(jobs, backend="auto"):
    """Install a finite preview. No population or input state is consulted."""
    y = ""
    for a in reversed(jobs):
        size = len(y)
        y = _east(a.length, a.invert, y, backend)
        y = home.preload(y, 5, TONES, backend) + ADAPTER
        y = home.preload(y, a.cut, turn.IDLE, backend) + a.data
        y = home.preload(y, 69, turn.TONE[:69], backend) + turn.packet(a.op)
        if len(y) - size != a.duration:
            raise AssertionError("bad return displacement")
    return y


def install(jobs, initial, backend="auto", right="0"):
    if initial not in (0, 1):
        raise ValueError("initial state must be zero or one")
    y = tape(tuple(jobs), backend)
    return Row(y + str(int(initial)), -len(y), right=right)


@dataclass(frozen=True)
class Visit:
    time: int
    state: int
    measured: int
    port: int
    result: int


def replay(jobs, initial=0, *, backend="auto", right="0", toggle=None):
    """Evolve one physical row. Optional toggle makes a separate diagnostic."""
    jobs = tuple(jobs)
    if toggle is not None and toggle not in range(len(jobs)):
        raise ValueError("no such job for a diagnostic change")
    if any(a.floor > a.word.count("1") for a in jobs):
        raise ValueError("the guaranteed class requires at least k ones per word")
    row = install(jobs, initial, backend, right)
    windows = [(0, 0, 1)]
    expected = [str(int(initial))]
    visits = []
    now, b, flip = 0, int(initial), None
    for i, a in enumerate(jobs):
        if a.word:
            windows.append((now + 69, -68 - len(a.data), len(a.data)))
            expected.append(a.data)
        keep, negate = turn.COMMANDS[a.op]
        e = (b & keep) ^ negate
        windows.append((now + 78, -59, 1))
        expected.append(str(e))
        contact = now + 69 + a.cut
        u = int(a.word.count("1") + e > a.floor)
        windows.append((contact, a.port - 16, 17))
        expected.append(ADAPTER + str(u))
        visits.append(Visit(now, b, contact, a.port, u))
        if i == toggle:
            flip = contact, a.port
            u ^= 1
        label = 5 if u else 7
        windows.append((contact + 5, a.port - 11, len(home.packet(label))))
        expected.append(home.packet(label))
        b = u ^ int(a.invert)
        now += a.duration
        windows.append((now, 0, 1))
        expected.append(str(b))
    engine, raw = sample(row, windows, backend, flip=flip)
    for window, actual, reference in zip(windows, raw, expected, strict=True):
        if actual != reference:
            raise AssertionError((window, actual, reference))
    return engine, tuple(visits), int(raw[-1])


def _parse(text):
    op, k, bits = text.split("/")
    if op.startswith("=") and len(op) == 3:
        return equality(bits, int(k), op[1], int(op[2]))
    return Job(bits, int(k), op.rstrip("!"), op.endswith("!"))


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("jobs", nargs="+", type=_parse, metavar="OP/K/BITS",
                      help="I, N, 0 or 1 with optional ! for inverted output, "
                           "or =I0 for equality, passing I and resetting to 0")
    args.add_argument("--initial", type=int, default=0)
    args.add_argument("--toggle", type=int)
    app = args.parse_args()
    engine, visits, last = replay(app.jobs, app.initial, toggle=app.toggle)
    print(engine)
    for v in visits:
        print(f"tick {v.time} site 0 = {v.state}   tick {v.measured} site {v.port} = {v.result}")
    print(f"tick {sum(j.duration for j in app.jobs)} site 0 = {last}")


if __name__ == "__main__":
    main()
