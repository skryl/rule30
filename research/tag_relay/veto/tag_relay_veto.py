"""The QueueVeto family, with a common stationary receiver for all four bit pairs."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ADMIT, PIN, ROTATE, compile_turn
from research.general.orbits.orbits import sample
from research.tag_relay.head.tag_relay_head import _expand, old
from research.tag_relay.stock.tag_relay_stock import PERIOD, assemble

MASKS = (0xCC, 0x22, 8, 4, 3, 4)
RULES = ("1", "0", "00100", "", "")


def seed(bits, r=0, s=0):
    if len(bits) != 2 or set(bits)-{"0", "1"} or r < 0 or s < 0:
        raise ValueError("expected two bits and nonnegative gap lengths")
    return "01000"*3+"00000"*r+bits[0]+"1000"+"00000"*s+bits[1]+"0100"


@lru_cache(maxsize=6)
def contact(k):
    if k not in range(6):
        raise ValueError("invalid contact")
    file = REPO_ROOT/"Rule30"/"TagRelayVetoKeys.lean"
    keys = re.findall(r'"([012]+)"', file.read_text())
    if len(keys) != 6:
        raise AssertionError("missing return plans")
    return compile_turn(MASKS[k])[:-189]+_expand(keys[k], 189)


def program(r=0, s=0, extra=6):
    """The same program serves 00, 01, 10 and 11."""
    if extra < 1:
        raise ValueError("supply at least one turn after the generated test")
    base = seed("00", r, s)
    turns = [old(int(d)) for d in base]
    turns[15+5*r] = turns[len(base)-5] = compile_turn(ROTATE)
    turns.extend((old(0), old(0), old(0), contact(0), contact(1)))
    tail = (contact(2), contact(3), contact(4), contact(5), old(0))
    return tuple(turns)+tuple(tail[k % 5] for k in range(extra))


def source(bits, r=0, s=0, extra=6, *, flip=None):
    """Independent cyclic tag run, plus the permitted single-pin interventions."""
    w = seed(bits, r, s)
    trial = len(w)+4
    n = trial+1+extra
    if extra < 1:
        raise ValueError("at least one post-trial step is required")
    if flip is not None and not (flip in (15+5*r, len(w)-5) or
            (bits in ("01", "10") and (flip == trial or flip in range(trial+3, n, 5)))):
        raise ValueError("choose one of the two admissions, a live trial or a live renewal")
    tapes = [w]
    states = []
    reported = False
    for k in range(n):
        states.append(reported)
        d = w.startswith("1") ^ (flip == k)
        if k == trial:
            reported = d
        if k > trial and k == flip:
            reported = False
        w = w[1:] + (RULES[k % 5] if d else "")
        tapes.append(w)
    return tuple(tapes), tuple(states)


@dataclass(frozen=True)
class Result:
    states: tuple[int, ...]
    heads: str
    fired: tuple[int, ...]
    sensor: str


def replay(bits, r=0, s=0, extra=6, *, flip=None, backend="auto"):
    """Read the register, raw pin and every candidate sensor window on one cone."""
    tapes, expected = source(bits, r, s, extra, flip=flip)
    cards = program(r, s, extra)
    board = assemble(cards, int(bits+"1", 2)^4, backend, full=False)
    n = len(cards)
    end = n*PERIOD+SENSOR
    windows = [(t, SENSOR, 1) for t in range(end)]
    for k in range(n):
        t = PERIOD*k
        windows.extend(((t, 0, 11), (t+ANCHOR, START, len(SPATIAL)), (t+ADMIT, PIN, 1)))
    windows.sort(key=lambda w: w[0])
    change = None if flip is None else (PERIOD*flip+ADMIT, PIN)
    _, samples = sample(board, windows, backend, flip=change)
    sensor = "".join(v for w, v in zip(windows, samples) if w[1] == SENSOR)
    rest = [v for w, v in zip(windows, samples) if w[1] != SENSOR]
    heads = "".join(rest[2::3])
    if heads != "".join((w+"0")[0] for w in tapes[:-1]):
        raise AssertionError(("wrong queue head", heads, tapes))
    states = []
    for k, (cells, panel, mark) in enumerate(zip(rest[::3], rest[1::3], expected)):
        i = int(cells[4]+cells[6:8], 2)
        if not cells.startswith(packet(i)) or (i == 4) != mark:
            raise AssertionError(("register", k, cells, mark))
        if (panel == SPATIAL) != mark or int(sensor[k*PERIOD+MARK]) == mark:
            raise AssertionError(("sensor", k, mark))
        states.append(i)
    fired = tuple(positions(sensor, VERTICAL))
    if fired != tuple(PERIOD*k+ANCHOR for k, on in enumerate(expected) if on):
        raise AssertionError(("unexpected alarm", fired))
    return Result(tuple(states), heads, fired, sensor)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", choices=("00", "01", "10", "11"))
    parser.add_argument("--r", type=int, default=0)
    parser.add_argument("--s", type=int, default=0)
    parser.add_argument("--extra", type=int, default=6)
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    z = replay(args.bits, args.r, args.s, args.extra, flip=args.flip)
    print("initial tape", seed(args.bits, args.r, args.s))
    print("true heads", z.heads)
    print("registers", "".join(map(str, z.states)))
    print("starts", z.fired)
