"""Expose and edit a whole cyclic-tag append on a fixed Rule 30 return."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, SPIN, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock,
)
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, TAPES, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


APPENDANTS = ("11", "01", "", "01", "1", "111", "", "")
LOOP = ("1", "11", "101", "01", "1", "1", "111", "11")
CONTACT = 62231
SITE = 3379
SENDER = 231851
RECEIVERS = (29403, 388820)
WINDOW = 3353


@lru_cache(maxsize=1)
def _keys():
    text = (REPO_ROOT/"Rule30"/"TagRelayPermitKeys.lean").read_text()
    keys = re.findall(r'"([012]+)"', text)
    if len(keys) != 9:
        raise ValueError("expected one lead and eight receiver certificates")

    def expand(digits, cost):
        ops = tuple(op for d in digits for op in COMMANDS[int(d)])
        pad = cost-len(ops)
        if pad < 0 or pad % 9:
            raise ValueError("wrong spin padding")
        return (SPIN,)*pad + ops

    return expand(keys[0], 220), tuple(expand(s, 552) for s in keys[1:])


def commands(appendant):
    """Compile just one appendant, with no reference to the queue."""
    if set(appendant)-{"0", "1"}:
        raise ValueError("an appendant must be binary")
    # A noncanonical appendant can never be issued on a fitting orbit.
    card = TAPES.index(appendant) if appendant in TAPES else TAPES.index("")
    lead, follow = _keys()
    return (LAND + lead + (SPIN,)*9 + (SENDER, RECEIVERS[card == 0])
            + (SPIN,)*9 + follow[card])


def script(appendants, turns):
    if turns < 1 or not appendants:
        raise ValueError("expected positive duration and a nonempty cyclic table")
    return tuple(appendants[k % len(appendants)] for k in range(turns))


@lru_cache(maxsize=2)
def _tape(cards, backend):
    # Invert unmodified Holly control and launch strips. None of these
    # data depend on which permits will be asserted in the trajectory.
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = ""
    for a in reversed(cards):
        y = load(commands(a), y, backend)
        y = preload(y, 314, clock(), backend)
        y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
        y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
        y = load(SEND, y+"0"*1280, backend)
    if len(y) != PERIOD*len(cards):
        raise AssertionError("wrong control length")
    return y


def board(turns, initial="1", appendants=APPENDANTS, *, backend="auto", right="0"):
    """One finite cone, padded by one turn for complete column coverage."""
    if initial not in TAPES:
        raise ValueError("initial tape must fit and end in 1, or be empty")
    if turns < 1:
        raise ValueError("expected a positive turn count")
    y = _tape(script(appendants, turns+1), backend)
    return Row(y+packet(TAPES.index(initial)), -len(y), right=right)


def source(turns, initial="1", appendants=APPENDANTS, *, flip=None):
    """Reference semantics for the bounded-source theorem, never used by board."""
    if initial not in TAPES:
        raise ValueError("initial tape must fit and end in 1, or be empty")
    if flip is not None and flip not in range(turns):
        raise ValueError("select a permit before the last return")
    words = [initial]
    for k, a in enumerate(script(appendants, turns)):
        w = words[-1]
        u = w[1:] + (a if w.startswith("1") ^ (k == flip) else "")
        if u not in TAPES:
            raise ValueError(f"result at turn {k+1} falls outside the three-slot proof")
        words.append(u)
    return tuple(words)


@dataclass(frozen=True)
class Trace:
    backend: str
    tapes: tuple[str, ...]
    permits: tuple[int, ...]
    amounts: tuple[int, ...]
    sensor: str
    alarms: tuple[int, ...]


def replay(turns=9, initial="1", appendants=APPENDANTS, *, flip=None,
           backend="auto", right="0"):
    """Check one orbit, reading site 3379 before an optional one-cell change."""
    cards = script(appendants, turns)
    if flip is not None and flip not in range(turns):
        raise ValueError("select a permit before the last return")
    row = board(turns, initial, appendants,
                backend=backend, right=right)
    edit = None if flip is None else (PERIOD*flip+CONTACT, SITE)
    windows = [(t, SENSOR, 1) for t in range(PERIOD*turns)]
    for k in range(turns):
        t = PERIOD*k
        windows.extend(((t, 0, 11), (t+ANCHOR, START, len(SPATIAL)),
                        (t+CONTACT, WINDOW, 28)))
    windows.append((turns*PERIOD, 0, 11))
    windows.sort(key=lambda w: w[0])
    backend, samples = sample(row, windows, backend, flip=edit)
    column = "".join(w for w in samples if len(w) == 1)
    frames = [w for w in samples if len(w) != 1]
    actual = tuple(TAPES[int(v[4]+v[6:8], 2)] for v in frames[::3])
    expected = source(turns, initial, appendants, flip=flip)
    if actual != expected:
        raise AssertionError((actual, expected))
    for k, (v, w) in enumerate(zip(frames[::3], actual)):
        if not v.startswith(packet(TAPES.index(w))):
            raise AssertionError(("register", k, v))
    permits, amounts = [], []
    for k, a in enumerate(cards):
        w = actual[k]
        panel, cells = frames[3*k+1:3*k+3]
        op = RECEIVERS[a == "1"]
        if cells[:19] != word(op, 19):
            raise AssertionError(("receiver command", k, cells[:19]))
        tail = tuple(map(int, cells[19:]))
        pin = tail[7]
        pending = (int(not tail[8] or (tail[5] and not tail[1])), tail[5])
        if (pin, *pending) != tuple(map(int, w.ljust(3, "0"))):
            raise AssertionError(("permit and waiting bits", k, pin, pending))
        permits.append(pin)
        amounts.append(len(a)*(pin ^ (k == flip)))
        if len(actual[k+1]) != len(w[1:])+amounts[-1]:
            raise AssertionError(("amount", k))
        if (panel == SPATIAL) != (not w) or int(column[k*PERIOD+MARK]) != bool(w):
            raise AssertionError(("alarm or heartbeat", k))
    starts = tuple(positions(column, VERTICAL))
    if starts != tuple(k*PERIOD+ANCHOR for k, w in enumerate(actual[:-1]) if not w):
        raise AssertionError(("vertical word", starts))
    return Trace(backend, actual, tuple(permits), tuple(amounts), column, starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cycle", type=int, default=0)
    args = parser.parse_args()
    if args.cycle < 0:
        parser.error("a cycle number must be nonnegative")
    base = 8*args.cycle
    normal = replay(base+9)
    print("ordinary orbit", " → ".join(normal.tapes))
    print("amounts", normal.amounts)
    for k in (base+1, base+3):
        changed = replay(base+9, flip=k)
        print(f"flip site {SITE} on tick {PERIOD*k+CONTACT}")
        print(" → ".join(w or "ε" for w in changed.tapes))
        print("alarm starts", changed.alarms)
        print("missing highs", [t for t, (a, b) in enumerate(zip(normal.sensor, changed.sensor))
                                if a != b])


if __name__ == "__main__":
    main()
