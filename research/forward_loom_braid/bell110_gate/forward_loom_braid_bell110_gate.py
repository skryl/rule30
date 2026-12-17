"""Four independent inputs drive a stationary Rule 30 alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_braid.bell110.forward_loom_braid_bell110 import RECEIVE, SEND
from research.forward_loom_braid.bell110_clock.forward_loom_braid_bell110_clock import SENSOR, WORD, hits
from research.forward_loom_braid.bell110_dock.forward_loom_braid_bell110_dock import PERIOD, _block, tape
from research.forward_loom_braid.bell110_clock.forward_loom_braid_bell110_literal import LEFT, ROW_WORD
from research.hidden_tile.holly.hidden_tile_holly import word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PINS = (1, 2, 5, 7)


def packet(pins):
    if len(binary(pins)) != 4:
        raise ValueError("supply four pins in site order 1, 2, 5, 7")
    return word(16+sum(int(v)<<i for v, i in zip(pins, PINS)), 8)


@lru_cache(maxsize=8)
def program(laps, backend="auto"):
    # A complete extra guard for the final vertical starts.
    end = tape(1, backend=backend)[-881:]
    return _block(tape(laps, end, backend), SEND, 26, 17, backend)


def board(laps, pins="0011", *, east="", right="0", backend="auto"):
    data = packet(pins)
    west = program(laps, backend)
    return Row(west+data+binary(east), -len(west), right=right)


@dataclass(frozen=True)
class Trace:
    backend: str
    gates: tuple[str, ...]
    returns: str
    starts_checked: int
    marks: tuple[int, ...]


def replay(laps=2, pins="0011", *, stop=None, east="", right="0", backend="auto"):
    """An optional pair (lap, site) flips a stop wire after that tick is sampled."""
    if laps <= 0:
        raise ValueError("need at least one lap")
    if stop is not None and (stop[0] not in range(laps) or stop[1] not in (1, 2)):
        raise ValueError("choose a valid lap and stop site 1 or 2")
    row = board(laps, pins, east=east, right=right, backend=backend)
    count = PERIOD*laps
    gates, returned, wanted = [], [], []
    checks = {}
    for k in range(laps):
        t = PERIOD*k
        checks[t, -26, 34] = word(SEND, 26)+packet(pins)
        if stop is not None and k == stop[0]:
            i = stop[1]-1
            pins = pins[:i]+str(1-int(pins[i]))+pins[i+1:]
        gates.append(pins)
        bit = "1" if pins == "0011" else "0"
        returned.append(bit)
        checks[t+17, -40, 40] = word(RECEIVE, 31)+"0"*8+bit
        if bit == "0":
            wanted.append(t+1338)
        pins = "00"+bit*2
    checks[count, -26, 34] = word(SEND, 26)+packet(pins)
    probes = sorted(checks)
    full = [(t, LEFT, len(ROW_WORD)) for t in range(count)]
    full += [(count+i, SENSOR, 1) for i in range(len(WORD)-1)]
    probes = sorted(full+probes)
    change = None if stop is None else (PERIOD*stop[0], stop[1])
    name, raw = sample(row, probes, backend=backend, flip=change)
    cells = dict(zip(probes, raw, strict=True))
    for p in checks:
        if cells[p] != checks[p]:
            raise AssertionError((p, checks[p], cells[p]))
    marks = tuple(t for t in range(count) if cells[full[t]] == ROW_WORD)
    col = "".join(cells[p][SENSOR-LEFT] for p in full[:count])+"".join(cells[p] for p in full[count:])
    if marks != tuple(wanted) or hits(col) != marks:
        raise AssertionError((wanted, marks, hits(col)))
    return Trace(name, tuple(gates), "".join(returned), count, marks)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("laps", type=int, nargs="?", default=2)
    parser.add_argument("--pins", default="0011")
    parser.add_argument("--stop", nargs=2, type=int, metavar=("LAP", "SITE"))
    args = parser.parse_args()
    print(replay(args.laps, args.pins, stop=args.stop))


if __name__ == "__main__":
    main()
