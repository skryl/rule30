"""Feed a generated overflow into a recurrent, isolated Rule 30 switch."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL
from research.penta.splice.penta_splice import bits
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PLATE, SENSOR, scan
from research.penta_toll.station.penta_toll_station import ADDR, PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import turn
from research.penta_toll_swift.switch.penta_toll_swift_switch import latch, program


LOOP = (("last", (0, 2, 1, 3)), ("burst", (1, 3, 0, 4)))
HANDOFF = ("burst", (0, 4, 0, 4))
CYCLE = 2*PERIOD


class Reading(NamedTuple):
    generated: str
    handoff: int
    enabled: int
    at_seven: str
    next_at_six: str
    received_at_five: str
    alarms: tuple
    differing_rays: tuple


def packet(q, b):
    if q not in (0, 1) or b not in (0, 1):
        raise ValueError("expected a phase and an enable bit")
    return bits(PACKETS[ADDR["low"][2*(1-q)+b]], 8)


def commands(word, cycles):
    if cycles < 1:
        raise ValueError("expected a positive number of cycles")
    early = () if word is None else program(word, 0)[:-1]+(HANDOFF,)
    return early + LOOP*cycles


@lru_cache(maxsize=3)
def western(word, cycles, backend):
    west = ""
    for key, targets in reversed(commands(word, cycles)):
        west = turn(west, key, targets, False, backend)
    return west


def install(q, b, cycles, *, word=None, backend="auto"):
    if word is not None and b != 1:
        raise ValueError("the arithmetic run sets its own enable bit")
    first = packet(q, b) if word is None else latch(q)
    west = western(word, cycles, backend)
    return Row(west+first, -len(west))


def replay(q=1, b=1, cycles=2, *, word=None, flip=None, full=True, backend="auto"):
    """The optional edit follows the selected site-7 reading in the enabled loop."""
    if flip is not None and (not 0 <= flip < cycles or not b):
        raise ValueError("expected an enabled loop and an in-range diagnostic index")
    row = install(q, b, cycles, word=word, backend=backend)
    delay = 0 if word is None else 3*PERIOD*(len(word)+1)
    end = delay+CYCLE*cycles
    assert -row.start == end
    edit = None if flip is None else (delay+CYCLE*flip, 7)
    points = [(t, SENSOR, 1) for t in range(end+SENSOR+1)] if full else []
    gates = set()
    for t in range(0, delay, 3*PERIOD):
        gates.update(((t, 7, 1), (t+2, 5, 1), (t+PERIOD+1, 5, 1),
                      (t+PERIOD+2, 3, 3), (t+2*PERIOD, 4, 2)))
    for t in range(delay, end, CYCLE):
        gates.update(((t, 0, 8), (t+1, 6, 1), (t+2, 5, 1), (t+PERIOD, 0, 8)))
    gates.add((end, 0, 8))
    for t in range(0, end, PERIOD):
        gates.add((t+ANCHOR, PLATE, len(SPATIAL)))
    # Equal earlier readings come from the restored west. A disagreement
    # at the crossing excludes a period dividing the indicated delay.
    if flip is None:
        for i in range(cycles.bit_length()):
            d = CYCLE << i
            for t in range(delay+d, end+1, CYCLE):
                gates.add((t-d, 7-d, 1))
    points.extend(gates)
    points.sort()
    assert min(i-t for t, i, _ in points) == row.start
    _, data = sample(row, points, backend, flip=edit)
    column = "".join(v for (_, i, _), v in zip(points, data, strict=True) if i == SENSOR)
    raw = {p: v for p, v in zip(points, data, strict=True) if p[1] != SENSOR}
    reports = tuple(t+ANCHOR for t in range(0, end, PERIOD)
                    if raw[t+ANCHOR, PLATE, len(SPATIAL)] == SPATIAL)
    if full:
        assert scan(column) == reports

    generated = ""
    if word is not None:
        carry = q
        for j, digit in enumerate(word+"0"):
            t = 3*PERIOD*j
            assert raw[t, 7, 1] == raw[t+2, 5, 1] == str(carry)
            assert raw[t+PERIOD+1, 5, 1] == digit
            outputs = raw[t+PERIOD+2, 3, 3]
            assert outputs[2] == str(carry ^ int(digit))
            carry &= int(digit)
            assert outputs[0] == str(carry)
            assert raw[t+2*PERIOD, 4, 2] == outputs[2]+str(1-carry)
            generated += outputs[2]
        assert int(generated[::-1], 2) == int(word[::-1] or "0", 2)+q
        q, b = 1, int(generated[-1])
        assert raw[delay, 0, 8][7] == raw[delay, 0, 8][4] == generated[-1]
    if flip is not None and not b:
        raise ValueError("the diagnostic requires a high overflow")

    seven = six = five = ""
    for m in range(cycles):
        t = delay+CYCLE*m
        first = raw[t, 0, 8]
        assert first == packet(q, b)
        seven += first[7]
        q ^= int(m == flip)
        west, pulse, receipt = raw[t+1, 6, 1], raw[t+2, 5, 1], raw[t+PERIOD, 0, 8]
        assert receipt == bits(PACKETS[ADDR["report"][2*(1-q)+b]], 8)
        assert pulse == packet(q, b)[7]
        if b:
            assert first[5:7] == "10"
            assert west == str(1-q) == receipt[5] == raw[t+CYCLE, 0, 8][7]
        six += west
        five += receipt[5]
        q ^= 1
    assert raw[end, 0, 8] == packet(q, b)
    seven += raw[end, 0, 8][7]
    assert reports == tuple(delay+CYCLE*j+ANCHOR
                            for j, bit in enumerate(five) if b and bit == "0")

    differing = []
    if flip is None:
        for i in range(cycles.bit_length()):
            d = CYCLE << i
            start = 1 << i
            left = [raw[delay+CYCLE*m-d, 7-d, 1] for m in range(start, cycles+1)]
            assert len(set(left)) == 1
            witnesses = tuple(m for m in range(start, cycles+1) if seven[m] != left[0])
            assert all(m in witnesses or m+1 in witnesses for m in range(start, cycles))
            differing.append((d, witnesses))
    return Reading(generated, delay, b, seven, six, five, reports, tuple(differing))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", help="arithmetic prefix in least-significant-first order")
    parser.add_argument("--phase", type=int, choices=(0, 1), default=1,
                        help="initial carry in arithmetic mode or initial loop phase")
    parser.add_argument("--disable", action="store_true", help="start the standalone loop disabled")
    parser.add_argument("--cycles", type=int, default=2)
    parser.add_argument("--flip", type=int, help="diagnostic edit at loop index")
    parser.add_argument("--quick", action="store_true", help="check spatial matches only at launches")
    args = parser.parse_args()
    print(replay(args.phase, int(not args.disable), args.cycles, word=args.word,
                 flip=args.flip, full=not args.quick))
