"""Two actual 0110 transmissions. The first misses, its successor is heard."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.siren.compass_siren import FLAG
from research.double_relay.reel_feed.double_relay_reel_feed import code
from research.double_relay.reel_station.double_relay_reel_station import ANCHOR, PERIOD, SENSOR, START, seed
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program

WINDOWS = ((66, -28, 4), (12213, 11, 3), (12294, -30, 6), (12304, -34, 9), (12322, -41, 8))
EDITS = {"first1": (66, -27), "first2": (66, -26), "open": (66, -24),
         "head1": (12213, 11), "head2": (12213, 12),
         "next1": (12294, -27), "next2": (12294, -26), "close": (12294, -24)}


def source():
    """Compact Siren and padded Siren at the five relevant pops."""
    compact = [w for _, w in Program((FLAG,)).states("1", 5)][1:]
    padded = [w for _, w in Program((FLAG, FLAG, FLAG, "")).states("1000", 8)][4:]
    if compact != padded:
        raise AssertionError("Siren source disagreement")
    return tuple(compact)


@dataclass(frozen=True)
class Trace:
    backend: str
    words: tuple
    fields: tuple
    packets: tuple
    column: str
    starts: tuple


def replay(a=1, rounds=4, *, edit=None, busy=False, right="0", backend="auto"):
    """The input bit and fault never affect initialization of the western tape."""
    if a not in (0, 1) or rounds < 2:
        raise ValueError("expected a bit and at least two rounds")
    if edit is not None and (edit not in EDITS or not a or busy):
        raise ValueError("expected a named intervention on the positive one-high run")
    if busy and not a:
        raise ValueError("the all-high comparison starts with a one")
    row = seed("101" if a else "001", "1"+("1" if busy else "0")*rounds, right, backend)
    windows = list(WINDOWS)
    windows.extend((t, SENSOR, 1) for t in range(PERIOD*rounds))
    for j in range(rounds):
        t = PERIOD*j
        windows.extend(((t, 0, 8), (t+66, -28, 5), (t+ANCHOR, START, len(SPATIAL)),
                        (t+12205, 20, 4), (t+PERIOD, 0, 8)))
    windows.sort()
    name, data = sample(row, windows, backend, flip=EDITS.get(edit))
    points = dict(zip(windows, data))
    column = "".join(s for (_, j, _), s in zip(windows, data) if j == SENSOR)
    hits = tuple(starts(column))
    words = tuple(points[x] for x in WINDOWS)
    fields = tuple(points[j*PERIOD+66, -28, 5] for j in range(rounds))
    packets = tuple(points[j*PERIOD+12205, 20, 4] for j in range(rounds))
    lamps = tuple(t for (t, j, _), w in points.items() if j == START and w == SPATIAL)
    if hits != lamps or hits != tuple(j*PERIOD+ANCHOR for j, v in enumerate(packets) if v == FLAG):
        raise AssertionError(("alarm", hits, lamps, packets))
    if edit is None and a:
        if words != source():
            raise AssertionError(("raw queue windows", words))
        visits = range(1, rounds, 3 if busy else 1)
        expected = tuple(j*PERIOD+ANCHOR for j in visits)
        if fields[:2] != ("01100", "01101"):
            raise AssertionError(("gate did not open", fields))
    else:
        expected = (ANCHOR,) if edit == "open" else ()
    if hits != expected:
        raise AssertionError(("unexpected detector start", hits, expected))
    if edit is None:
        if words[0][1] != str(a) or words[1][0] != str(a):
            raise AssertionError(("incorrect intermediate head", words))
        if points[PERIOD, 0, 8][7] != str(a) or fields[1][4] != str(a):
            raise AssertionError("broken link from intermediate head to gate")
        if not busy:
            expected = tuple((FLAG if a or k == 1 else "0011")+str(int(a and k > 0))
                             for k in range(rounds))
            if fields != expected:
                raise AssertionError(("wrong aligned field", fields))
    if edit in ("first1", "first2"):
        if words[1][0] != "0" or points[PERIOD, 0, 8] != word(code("101"), 8) or fields[1] != "01100":
            raise AssertionError("broken causal test")
    return Trace(name, words, fields, packets, column, hits)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("input", type=int)
    cli.add_argument("--edit", choices=EDITS)
    cli.add_argument("--busy", action="store_true")
    cli.add_argument("--rounds", type=int, default=4)
    args = cli.parse_args()
    report = replay(args.input, args.rounds, edit=args.edit, busy=args.busy)
    print("Raw words", *report.words)
    print("Send fields", *report.fields)
    print("Received", *report.packets)
    print(f"{report.backend}, {len(report.column)} samples, starts {report.starts}")
