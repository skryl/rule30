"""Two raw Rule 30 cells at a scheduled command. The scheduler is external.

The finite seed is a shifted row from a single one. A separate moving
strip computes the two offsets using only the command number. Every
decision on the encoded input is sampled by the ordinary orbit runner.
"""
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


def strip(ticks, bits):
    """Bit i is site ticks-i. No cell farther west can affect this strip."""
    mask, x = (1 << bits)-1, 1
    for _ in range(ticks):
        x = (x ^ ((x << 1) | (x << 2))) & mask
    return x


@lru_cache(maxsize=64)
def distance(rank):
    """First one strictly west of the permanent leading one at age 2^rank."""
    if rank < 0:
        raise ValueError("negative rank")
    bits = 32
    while True:
        west = strip(1 << rank, bits) & ~1
        if west:
            return (west & -west).bit_length()-1
        bits *= 2


def seed(word):
    age = body(word)
    return Row(bin(strip(age, 2*age+1))[2:], -2*age)


def scale(row):
    """The first occupied site gives the initial rear scale."""
    if ("1" not in row.data or set(row.left+row.right) != {"0"} or
            row.start+row.data.rfind("1") != 0):
        raise ValueError("expected blank tails and a leading one at site zero")
    west = row.start+row.data.index("1")
    if west % 2:
        raise ValueError("odd separation of the extremes")
    rear = 1
    while 2*rear <= -west:
        rear *= 8
    return rear


@dataclass(frozen=True)
class Visit:
    tick: int
    sites: tuple[int, int]
    raw: str
    rear: int

    @property
    def head(self):
        if self.raw[0] == "1":
            return "1"
        return None if self.raw[1] == "1" else "0"


def observe(row, program, visits, backend="auto"):
    """Read only the patch, table, and simulation bound. Leave the patch alone."""
    if visits < 0:
        raise ValueError("negative visit count")
    rear = scale(row)
    t, front = 4, 1
    log = []
    for n in range(visits):
        sites = (t-distance(3*n+1), t-distance(3*n+2))
        _, raw = sample(row, [(t, i, 1) for i in sites], backend)
        point = Visit(t, sites, "".join(raw), rear)
        log.append(point)
        if point.head is None:
            break
        t += (22 if point.head == "1" else 24)*front
        front *= 8
        if point.head == "1":
            for bit in program.rules[n % len(program.rules)]:
                t += rear*(4+2*int(bit))
                rear *= 8
    return log


def replay(program, word, visits, backend="auto"):
    """Independent reconstruction of the seed, then a source check after observation."""
    row = seed(word)
    age = body(word)
    _, check = sample(Row("1"), [(age, -age, 2*age+1)], backend)
    if check != [row.data]:
        raise AssertionError("seed disagrees with the single-cell light cone")
    log = observe(row, program, visits, backend)
    states = program.states(word, max(0, visits-1)) if visits else []
    for n, (point, (_, v)) in enumerate(zip(log, states, strict=True)):
        if point.head != (v[:1] or None) or point.rear != 8**(n+len(v)):
            raise AssertionError((point, v))
        if age+point.tick != 8**n*(body(v)+4):
            raise AssertionError("visit age differs from the source invariant")
    return log


if __name__ == "__main__":
    for point in replay(Program(("01", "", "")), "1", 4):
        print(point)
