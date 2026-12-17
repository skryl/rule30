"""A six-rule cyclic tag program on the fixed Holly register."""

from dataclasses import dataclass

from research.hidden_tile.holly_home.hidden_tile_holly_home import PATCH, PERIOD, board, stock, word
from research.general.orbits.orbits import sample

TAPES = ("1", "101", "11", "111", "", "001", "01", "011")
RULES = ("", "01", "", "011", "001", "11")
PULSE = 0x4d687c0e90779a7a005edf5e59b96b6e18540554155409e2ebe6d6c6d0b16c706606c34737b00
SENSOR = -850
START = -18929
ANCHOR = 965
MARK = 1291
SPATIAL = ("".join(str(stock(73+j)) for j in range(-18139, -29))
           + word(PATCH, 29) + word(PULSE, 308))
VERTICAL = "".join("0" if t == 326 else str(stock(13+10*t)) for t in range(18080))


def take(w, appendant):
    return w[1:] + (appendant if w.startswith("1") else "")


def command(appendant):
    # The physical table also needs values at unreachable inputs.
    # Only use a table on tapes whose complete next tape still fits.
    return tuple(int((take(w, appendant)+"000")[:3], 2) ^ 4 for w in TAPES)


def source(w, turns):
    if w not in TAPES or turns < 1:
        raise ValueError("choose a represented tape and a positive number of turns")
    history = [w]
    for k in range(turns):
        w = take(w, RULES[k % len(RULES)])
        if w not in TAPES:
            raise AssertionError("overflow")
        history.append(w)
    return tuple(history)


def positions(text, pattern):
    i = text.find(pattern)
    while i >= 0:
        yield i
        i = text.find(pattern, i+1)


@dataclass(frozen=True)
class Trace:
    backend: str
    tapes: tuple[str, ...]
    sensor: str
    alarms: tuple[int, ...]


def replay(w, turns=4, backend="auto", right="0"):
    """Read one raw orbit and scan every available one-column window."""
    expected = source(w, turns)
    commands = [command(RULES[k % len(RULES)]) for k in range(turns)]
    row = board(commands, TAPES.index(w), backend, right=right)
    windows = [(t, SENSOR, 1) for t in range(PERIOD*turns)]
    extra = []
    for k in range(turns):
        t = k*PERIOD
        extra.extend(((t, 4, 4), (t+ANCHOR, START, len(SPATIAL)), (t+MARK-1, -851, 3)))
    extra.append((turns*PERIOD, 4, 4))
    windows.extend(extra)
    windows.sort(key=lambda x: x[0])
    name, values = sample(row, windows, backend)
    column = "".join(v for v in values if len(v) == 1)
    items = [v for v in values if len(v) > 1]
    actual = tuple(TAPES[int(v[0]+v[2]+v[3], 2)] for v in items[::3])
    if actual != expected:
        raise AssertionError((actual, expected))
    for k, (tape, panel, gate) in enumerate(zip(actual, items[1::3], items[2::3])):
        if (panel == SPATIAL) != (tape == ""):
            raise AssertionError(("spatial word", k))
        if gate != ("100" if tape else "101"):
            raise AssertionError(("gate", k))
        if column[k*PERIOD+MARK] != ("1" if tape else "0"):
            raise AssertionError(("beat", k))
    alarms = tuple(positions(column, VERTICAL))
    marks = tuple(k*PERIOD+ANCHOR for k, tape in enumerate(actual[:-1]) if not tape)
    if alarms != marks:
        raise AssertionError(("vertical word", alarms, marks))
    return Trace(name, actual, column, alarms)


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", choices=TAPES)
    parser.add_argument("--turns", type=int, default=4)
    args = parser.parse_args()
    result = replay(args.tape, args.turns)
    print(f"{result.backend}, one orbit")
    print("tick     tape    rule    next    beat    alarm starts")
    for k, (w, v) in enumerate(zip(result.tapes, result.tapes[1:])):
        tick = PERIOD*k
        start = tick+ANCHOR
        appendant = RULES[k % len(RULES)]
        alarm = str(start) if start in result.alarms else "–"
        print(f"{tick:6d}   {w or 'ε':3s}     {appendant or 'ε':3s}     "
              f"{v or 'ε':3s}     {result.sensor[tick+MARK]}       {alarm}")


if __name__ == "__main__":
    main()
