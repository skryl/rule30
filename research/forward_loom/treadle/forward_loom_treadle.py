"""Stream two Rule 110 updates through a stationary Rule 30 register."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, SENSOR, SPATIAL, START, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import (
    ALTERNATE, ARRIVE, OPS, PERIOD, advance, board, expand, packet,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

ISSUE = ("326163464610", "326466080200")
SHIFT = ("2464410000", "4260286820")
BLOCK = 29*PERIOD


def commands(bits, *, warm=False):
    """One fixed string per fresh bit, with four masked startup blocks."""
    for k, ch in enumerate(binary(bits)):
        e = int(ch)
        lights = "5555" if warm or k >= 4 else "0000"
        yield from map(int, ISSUE[e]+"438"+lights+SHIFT[e])


@dataclass(frozen=True)
class Output:
    phases: tuple
    first: str
    second: str
    alarm: tuple


def station(i, op):
    pre, post = OPS[op]
    j = advance(pre, i)
    marked = len(expand(pre)) == 5 and j == 0
    return advance(post, (ALTERNATE if op == 8 else ARRIVE)[j]), marked


def outputs(phases, alarms, warm):
    words = [packet(i) for i in phases]
    first = "".join(w[7] for w in words[12::29])
    second = "".join(str(1-int(w[4])) for w in words[15::29])
    if warm:
        first = words[0][7]+str(1-int(words[0][4]))+first
    else:
        first, second = first[2:], second[4:]
    return Output(tuple(phases), first, second, tuple(alarms))


def trace(bits, *, warm=False, lower=False):
    """Fast phase-level reference. The raw replay below checks the cells."""
    if lower and not warm:
        raise ValueError("lowering the old answer requires the alternating entrance")
    i = (3 if lower else 0) if warm else 1
    phases = [i]
    alarms = []
    for k, op in enumerate(commands(bits, warm=warm)):
        i, marked = station(i, op)
        if marked:
            alarms.append(k*PERIOD+ANCHOR)
        phases.append(i)
    return outputs(phases, alarms, warm)


@lru_cache(maxsize=1)
def panel(bits, warm=False, backend="auto"):
    # Allow another visit for the light cone at site -869.
    ops = tuple(commands(bits, warm=warm))+(0,)
    z = board(ops, 0 if warm else 1, backend=backend)
    # The ten return sites are 643 when the alternating stream is warm.
    return Row(z.data+("01" if warm else ""), z.start)


@dataclass(frozen=True)
class Orbit:
    backend: str
    result: Output
    column: str


def replay(bits, *, warm=False, lower=False, backend="auto"):
    """Check all phase returns and scan every tick at the fixed sensor."""
    if not bits:
        raise ValueError("supply a nonempty stream prefix")
    expected = trace(bits, warm=warm, lower=lower)
    z = panel(bits, warm, backend)
    if lower:
        # Change x[7] alone. All initial samples include the change.
        i = 7-z.start
        assert z.data[i] == "1"
        z = Row(z.data[:i]+"0"+z.data[i+1:], z.start)
    n = 29*len(bits)
    samples = [(t, SENSOR, 1) for t in range(n*PERIOD)]
    samples.extend((k*PERIOD+ANCHOR, START, len(SPATIAL)) for k in range(n))
    samples.extend((k*PERIOD, 0, 11) for k in range(n+1))
    samples.sort()
    actual, data = sample(z, samples, backend)
    column = "".join(s for (_, j, _), s in zip(samples, data) if j == SENSOR)
    spatial = tuple(t for (t, j, _), s in zip(samples, data) if j == START and s == SPATIAL)
    phases = []
    for (t, j, _), s in zip(samples, data):
        if j != 0:
            continue
        labels = [i for i in range(9) if s.startswith(packet(i))]
        if len(labels) != 1:
            raise AssertionError((t, s, labels))
        phases.append(labels[0])
    answer = outputs(phases, tuple(starts(column)), warm)
    if answer != expected or spatial != answer.alarm:
        raise AssertionError((answer, expected, spatial))
    return Orbit(actual, answer, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="fresh raw bits in arrival order")
    parser.add_argument("--warm", action="store_true", help="begin after raw 0101")
    parser.add_argument("--lower", action="store_true", help="clear x[7] at that warm contact")
    parser.add_argument("--raw", action="store_true", help="run the full Rule 30 orbit")
    args = parser.parse_args()
    try:
        if args.raw:
            orbit = replay(args.bits, warm=args.warm, lower=args.lower)
            result = orbit.result
            print(orbit.backend, len(orbit.column), "ordinary ticks")
        else:
            result = trace(args.bits, warm=args.warm, lower=args.lower)
            print("phase reference")
    except ValueError as exc:
        parser.error(str(exc))
    print("first ", result.first)
    print("second", result.second)
    print("alarm starts", result.alarm)


if __name__ == "__main__":
    main()
