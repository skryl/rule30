"""Start a bounded cyclic tag run by choosing a single initial Rule 30 cell."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_four_station.hidden_tile_holly_four_station import ADMIT, PERIOD, PIN, tape
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row

PROGRAM = Program(("110", "", ""))
RETURN = PERIOD - ADMIT
REPORT = RETURN + ANCHOR
PULSE = RETURN + MARK


@lru_cache(maxsize=2)
def template(turns, backend):
    """Compute the common starting cone once, independently of the input bit."""
    y = tape("N"*(turns+2), backend)
    base = Row(y+packet(0), -len(y))
    left, end = ADMIT-len(y), ADMIT+11
    _, (data,) = sample(base, [(ADMIT, left, end-left)], backend)
    return Row(data, left)


def initial(head, turns, backend="auto"):
    if head not in (0, 1) or turns < 1:
        raise ValueError("choose a binary head and a positive turn count")
    row = template(turns, backend)
    j = PIN-row.start
    if row[PIN] != 0:
        raise AssertionError("invalid initial contact")
    return Row(row.data[:j]+str(1-head)+row.data[j+1:], row.start)


def decode(raw):
    """Drop right padding after complementing the four raw slots."""
    return "".join(str(1-int(b)) for b in raw).rstrip("1")


@dataclass(frozen=True)
class Result:
    backend: str
    tapes: tuple
    starts: tuple
    column: str


def replay(head, turns=4, *, backend="auto"):
    """Read two separate physical alarms and all post-return tape slots."""
    row = initial(head, turns, backend)
    # Select a single bit at initialization. No edits are passed to sample.
    points = [(0, PIN, 1), (1404, 1918, 1)]
    stop = PERIOD*turns+38
    for k in range(1, turns+1):
        start = (k-1)*PERIOD
        points.append((start+REPORT, START, len(SPATIAL)))
        t = k*PERIOD
        points.extend([(t, 2566, 1), (t+11, 2556, 1), (t+31, 2560, 1), (t+37, 2547, 1)])
    points.extend((t, SENSOR, 1) for t in range(stop))
    points.sort()
    actual, data = sample(row, points, backend)
    column = "".join(v for (_, x, _), v in zip(points, data) if x == SENSOR)
    raw = [v for (_, x, _), v in zip(points, data) if x != SENSOR]
    if int(raw[0]) != 1-head or raw[1] != raw[0]:
        raise AssertionError("incorrect conditional write")
    tapes, expected = [str(1-int(raw[0]))+"0"], []
    for k in range(turns):
        panel, last, third, first, second = raw[2+5*k:7+5*k]
        slots = first+str(1-int(second))+third+str(1-int(last))
        word = decode(slots)
        tapes.append(word)
        if word == "":
            expected.append(k*PERIOD+REPORT)
        if (panel == SPATIAL) != (word == "") or int(column[k*PERIOD+PULSE]) != bool(word):
            raise AssertionError(("alarm", k+1, word))
    reference = [w for _, w in PROGRAM.states(str(head)+"0", turns)]
    reference.extend([""]*(turns+1-len(reference)))
    if tapes != reference:
        raise AssertionError(("cyclic tag update", tapes, reference))
    starts = tuple(positions(column, VERTICAL))
    if starts != tuple(expected):
        raise AssertionError(("vertical word", starts, expected))
    return Result(actual, tuple(tapes), starts, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", choices=("10", "00"))
    parser.add_argument("--turns", type=int, default=4)
    args = parser.parse_args()
    try:
        result = replay(int(args.word[0]), args.turns)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"{result.backend}, tick 0 site {PIN} = {1-int(args.word[0])}")
    print("turn   tape")
    for k, word in enumerate(result.tapes):
        print(f"{k:4d}   {word or 'empty'}")
    print("alarm starts", result.starts)


if __name__ == "__main__":
    main()
