"""Three live sites, a stationary Rule 30 return and a clock-free alarm."""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.cyclic.scan_shuttle.cyclic_scan_shuttle import flight
from research.cyclic.scan_twin.cyclic_scan_twin import control
from research.double_relay.reel_feed.double_relay_reel_feed import KEY, SITES, code, update
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ARRIVE, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PERIOD = 12228
ANCHOR = 910
SENSOR = -851
START = -4946
UP = (12, 23, 3547574)
DOWN = (8, 11, 1587)
MIDDLE = {"10": 6, "01": 3, "11": 11}
PHASE = {6: 6, 3: 0, 11: 3}


def plate(fresh, target="", backend="auto"):
    """One round of the western supply, independent of all three inputs."""
    y = control((DOWN, (15, 26, KEY[fresh])), target, backend)
    y = flight(26, y, backend)
    y = control(((11, 15, 12383), UP), y, backend)
    if y[-3:] != "110" or len(y) != len(target)+PERIOD+3:
        raise AssertionError("invalid station boundary")
    return y[:-3]


@lru_cache(maxsize=12)
def west(stream, backend="auto"):
    y = ""
    for h in reversed(binary(stream)):
        y = plate(int(h), y, backend)
    return y


def seed(abc, stream, right="0", backend="auto"):
    y = west(stream, backend)
    return Row(y+word(code(abc), 8), -len(y), "0", right)


def arm(n, following=2):
    if n < 0 or following < 1:
        raise ValueError("expected nonnegative delay and at least one test visit")
    return "0"*n+"11"+"0"*following


@dataclass(frozen=True)
class Visit:
    tick: int
    actual: str
    operand: str
    middle: int
    contact: int
    result: str

    @property
    def phase(self):
        return PHASE[MIDDLE[self.result[:2]]]


@dataclass(frozen=True)
class Trace:
    backend: str
    visits: tuple
    column: str
    alarm: tuple


def _observe(row, visits, flip, backend):
    """Use one physical cone. An edited tick is sampled before its change."""
    windows = [(t, SENSOR, 1) for t in range(PERIOD*len(visits))]
    points = {}
    lamps = {}
    for v in visits:
        t = v.tick
        points[t, 0] = word(code(v.actual), 8)
        points[t+11, -1] = word(v.middle, 4)
        points[t+12, 1] = str(v.contact)
        points[t+23, -12] = packet(v.phase)
        points[t+12205, 14] = packet(ARRIVE[v.phase])
        points[t+12213, 11] = word(MIDDLE[v.result[:2]], 4)
        points[t+PERIOD, 0] = word(code(v.result), 8)
        lamps[t+ANCHOR] = v.phase == 0
        windows.append((t+ANCHOR, START, len(SPATIAL)))
    windows.extend((t, j, len(s)) for (t, j), s in points.items())
    windows.sort()
    name, samples = sample(row, windows, backend, flip=flip)
    raw = []
    for (t, j, _), s in zip(windows, samples):
        if j == SENSOR:
            raw.append(s)
        elif j == START:
            if (s == SPATIAL) != lamps[t]:
                raise AssertionError(f"wrong spatial alarm at tick {t}")
        elif s != points[t, j]:
            raise AssertionError(f"wrong packet at tick {t}, site {j}")
    column = "".join(raw)
    alarm = tuple(starts(column))
    if alarm != tuple(t for t in lamps if lamps[t]):
        raise AssertionError("unexpected occurrence in the continuous column")
    return Trace(name, tuple(visits), column, alarm)


def replay(abc, stream, *, right="0", edit=None, backend="auto"):
    """Check every vertical start that fits in the requested full periods."""
    if not binary(stream):
        raise ValueError("expected at least one incoming digit")
    flip = None
    if edit is not None:
        k, j = edit
        if k not in range(len(stream)) or j not in SITES:
            raise ValueError("expected an in-range visit and A, B or C")
        flip = PERIOD*k, SITES[j]
    # One extra plate supplies the last 851 initial cells of the sensor cone.
    row = seed(abc, stream+"0", right, backend)
    visits = []
    for i, h in enumerate(map(int, stream)):
        operand = abc
        if edit is not None and edit[0] == i:
            a = "ABC".index(edit[1])
            operand = abc[:a]+str(1-int(abc[a]))+abc[a+1:]
        result = update(operand, h)
        visits.append(Visit(i*PERIOD, abc, operand, MIDDLE[result[:2]],
                            1-int(result[0]), result))
        abc = result
    return _observe(row, visits, flip, backend)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("abc", help="three initial digits")
    parser.add_argument("stream", help="incoming C digits, in order")
    parser.add_argument("--edit", nargs=2, metavar=("VISIT", "DIGIT"))
    args = parser.parse_args()
    edit = (int(args.edit[0]), args.edit[1]) if args.edit else None
    r = replay(args.abc, args.stream, edit=edit)
    for v in r.visits:
        print(f"t={v.tick:6}  {v.actual}  input {v.operand}  contact {v.contact}  "
              f"phase {v.phase}  returns {v.result}")
    print(f"{r.backend}, {len(r.column)} consecutive samples, starts {r.alarm}")


if __name__ == "__main__":
    main()
