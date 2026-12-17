"""One physical eastern pickup, three uses of the same site-4 bit."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PLATE, SENSOR, scan
from research.penta_toll.station.penta_toll_station import ADDR, PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import PAIR, PICKUP, STATES, halfway, outgoing, triple, turn
from research.general.rule30.rule30 import Row, binary

LENGTH = 2*PERIOD
# (mode, toggle, enabled) for each slot. Three holds can all be used.
COLD = (("stop", False, False),)*3
VISITS = (("triple", True, True), ("choose", True, True), ("stop", False, True))
EXAMPLE = COLD + VISITS
# A single trit destination as in the fixed interpreter.
TRIT = COLD + tuple((mode, toggle, i == 2) for i, (mode, toggle, _) in enumerate(VISITS))


def mode(card):
    return card[0] if card[2] else "skip"


def header(j, card):
    first = PAIR[mode(card)][0]
    if j % 3 == 0:
        return first, STATES
    if first == "branch":
        return "holdBranch", ADDR["high"]
    if first == "burst":
        return "last", ADDR["low"]
    return "holdDark", ADDR["low"]


def dest(j, program):
    _, toggle, active = program[j]
    flip = toggle and active
    if j % 3 == 2:
        return outgoing(flip)
    _, addr = header(j+1, program[j+1])
    return tuple(addr[2*(q ^ (b and flip))+b] for q, b in product(range(2), repeat=2))


@lru_cache(maxsize=4)
def western(program, backend):
    y = ""
    for j in reversed(range(len(program))):
        card = program[j]
        first, _ = header(j, card)
        y = turn(y, PAIR[mode(card)][1], dest(j, program), j % 3 == 2, backend)
        y = turn(y, first, halfway(mode(card)), False, backend)
    assert len(y) == LENGTH*len(program)
    return y


def install(tail="", program=EXAMPLE, *, backend="auto"):
    binary(tail)
    if not program or len(program) % 3:
        raise ValueError("expected a nonempty sequence of three-slot groups")
    if any(m not in PAIR or t not in (0, 1) or a not in (0, 1) for m, t, a in program):
        raise ValueError("expected mode, toggle and enable")
    y = western(tuple(program), backend)
    return Row(y+bits(PACKETS[0], 8)+tail, -len(y))


class Result(NamedTuple):
    backend: str
    east: str
    register: str
    admitted: str
    taps: str
    alarms: tuple[int, ...]


def replay(tail="", program=EXAMPLE, *, backend="auto", full=True, flip=None):
    """The optional diagnostic inverts a single eastern cell before a group."""
    row = install(tail, program, backend=backend)
    if flip is not None and flip not in range(1, len(program)//3):
        raise ValueError("expected the index of a noninitial group")
    edit = None if flip is None else (3*LENGTH*flip-344, 220)
    end = -row.start
    points = [(t, SENSOR, 1) for t in range(end+SENSOR+1)] if full else []
    for j in range(len(program)):
        start = LENGTH*j
        points.extend([(start+5, -1, 1), (start+LENGTH-344, PICKUP[1], 1)])
        for t in (start, start+PERIOD):
            points.extend([(t, 0, 8), (t+8, -1, 1), (t+10205, -4707, 8),
                           (t+ANCHOR, PLATE, len(SPATIAL))])
    points.append((end, 0, 8))
    points.sort()
    name, data = sample(row, points, backend, flip=edit)
    column = "".join(v for (_, a, _), v in zip(points, data) if a == SENSOR)
    words = iter(v for (_, a, _), v in zip(points, data) if a != SENSOR)

    def check(state):
        packet = next(words)
        assert packet == bits(PACKETS[state], 8)
        return packet

    alarms = []
    q = b = 0
    east = register = admitted = taps = ""
    for j, card in enumerate(program):
        m, toggle, active = card
        i = 2*q+b
        _, chart = header(j, card)
        register += check(chart[i])[4]
        assert register[-1] == str(b)
        received = int(active and b)
        admitted += str(received)
        lights = next(words)+next(words)
        mid = halfway(mode(card))[i]
        check(mid)
        hit = m == "stop" and received and not q
        assert (next(words) == SPATIAL) == bool(hit)
        if hit:
            alarms.append(LENGTH*j+ANCHOR)
        check(mid)
        lights += next(words)
        assert lights == triple(m, q, received)
        taps += lights
        check(dest(j, program)[i])
        assert next(words) != SPATIAL
        east += next(words)
        q ^= received and toggle
        if j % 3 == 2:
            b = int(east[-1]) ^ (flip == (j+1)//3)
    check(STATES[2*q+b])
    if full:
        assert tuple(alarms) == tuple(positions(column, VERTICAL)) == scan(column)
    return Result(name, east, register, admitted, taps, tuple(alarms))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tail", nargs="?", default="")
    parser.add_argument("--trit", action="store_true")
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.tail, TRIT if args.trit else EXAMPLE, backend=args.backend, flip=args.flip))
