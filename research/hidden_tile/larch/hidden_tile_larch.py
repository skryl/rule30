"""Dormant Queue aperture and compact incoming-signal replay on exact cones."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.hidden_tile.cedar.hidden_tile_cedar import profile
from research.hidden_tile.elm.hidden_tile_elm import _wall
from research.hidden_tile.spruce.hidden_tile_spruce import band
from research.hidden_tile.yew.hidden_tile_yew import _panel, ray
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.fork.watch_head_fork import undo

SIZE = 16629
DATE = 13010
WIDTH = 2
BEAT = 101*2**WIDTH


def border(phase):
    return "".join(str(stock(-1, phase+t)+2*stock(0, phase+t)) for t in range(101))


@lru_cache(maxsize=4)
def desk(backend):
    return _panel("10", "00", backend)[-SIZE:-1]


@lru_cache(maxsize=8)
def pending(w, backend):
    return undo(45, desk(backend)[1-w:], border(20), backend)


def idle(w=SIZE, backend="auto"):
    """Direct loader for the full idle plate, including its 101-periodic east."""
    if not 2 <= w <= SIZE:
        raise ValueError("expected a plate width between 2 and 16629")
    data = undo(12965, pending(w, backend), border(84), backend)
    return Row(data, -w, right="".join(str(stock(i-1, 84)) for i in range(101)))


def replay_idle(backend="auto"):
    """First complete raw miss on the senderless plate."""
    row = idle(SIZE, backend)
    h = DATE-7987
    checks = [((DATE, DATE-SIZE, SIZE-1), desk(backend)),
              ((DATE, DATE-1, 1), "1"), ((DATE+1, DATE-1, 1), "1"),
              ((DATE+8642, h, 232), profile(0)[709:941]),
              ((DATE+8642, h+21, 12), band(5, 6)),
              ((DATE+8648, h+27, 12), band(8, 6))]
    return _check(row, checks, backend, ())


def _check(row, checks, backend, flips):
    windows, expected = zip(*sorted(checks))
    engine, actual = sample(row, windows, backend, flips=flips)
    for w, val, obs in zip(windows, expected, actual, strict=True):
        if val != obs:
            raise AssertionError(("physical mismatch", w, val[:40], obs[:40]))
    return engine


@lru_cache(maxsize=4)
def _compact(k, backend):
    if k < 0:
        raise ValueError("expected a nonnegative spacing index")
    n = BEAT*(k+1)-3
    data = _panel("01", pending(WIDTH, backend)+_wall(-ray(n)), backend)
    if len(data) != WIDTH+22998+423*n:
        raise AssertionError("incorrect patch length")
    return data


def install(b, k=0, backend="auto"):
    """The small two-ray gate, with a genuine distant Queue transmitter."""
    if b not in (0, 1):
        raise ValueError("expected a binary selector")
    return Row(_compact(k, backend)+str(int(b))+"1", -WIDTH)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    source: int
    writer: int
    flips: tuple[tuple[int, int], ...]
    first_tick: int
    prior_pulses: int
    alarm: bool
    final_pulse: int


def replay(b=1, k=0, backend="auto", veto=None):
    """Every stock check and every pulse up to the first arrival, from tick zero."""
    row = install(b, k, backend)
    if veto is not None and (not b or veto not in ("writer", "child")):
        raise ValueError("veto requires an occupied writer or child")
    c = len(row.data)-WIDTH-2
    flips = (() if veto is None else
             ((8642, c-7958),) if veto == "writer" else ((8740, c-7865),))
    sent = int(b and not veto)
    checks = [((8642, c-8696, 4340), profile(b)), ((8642, c-7966, 12), band(5+2*b, 6))]
    if not b:
        checks.append(((8648, c-7960, 12), band(8, 6)))
    if b and veto != "writer":
        checks.append(((8740, c-7875, 19), band(56, 9)))
    checks.append(((8740, c-7865, 1), str(int(b and veto != "writer"))))
    i = (369 if sent else 470)*(k+1)
    first = DATE+BEAT*i
    pairs = tuple(str(stock(-1, 84+t))+str(stock(0, 84+t)) for t in range(101))
    checks.extend(((t, t-1, 2), pairs[t % 101]) for t in range(first))
    if pairs[first % 101][0] != "1":
        raise AssertionError("expected a high nominal first ray")
    checks.append(((first, first-1, 2), "0"+str(1-sent)))
    for d in range(i+1):
        t = DATE+BEAT*d
        checks.append(((t+1, t-1, 1), str(1-int(d == i and sent))))
    engine = _check(row, checks, backend, flips)
    return Result(engine, len(row.data), c, int(b), flips, first, i, bool(sent), 1-sent)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--idle", action="store_true", help="replay the first full idle job")
    p.add_argument("--selector", type=int, default=1)
    p.add_argument("--index", type=int, default=0)
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", choices=("writer", "child"))
    args = p.parse_args()
    if args.idle:
        print(replay_idle(args.backend), "full idle aperture confirmed")
    else:
        print(replay(args.selector, args.index, args.backend, args.veto))
