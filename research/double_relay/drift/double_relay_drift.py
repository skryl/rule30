"""A live Y-zero branch from cancellation into rounded transfer in Rule 30."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.balance.double_relay_balance import BASE
from research.double_relay.joint.double_relay_joint import Observation, _natural
from research.double_relay.split.double_relay_split import ALARM, SITE, inspect as initial_read, seed
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


class Result(NamedTuple):
    first: int | None
    checked_through: int
    live: tuple
    raw: tuple


class Switch(NamedTuple):
    tick: int
    site: int
    real_pc_bit: int
    edited_pc_bit: int
    written: int
    held: int
    reloaded: int


@lru_cache(maxsize=2048)
def threshold(q):
    """First deviation from the stripe at tick 256*q+12 on one fixed stock."""
    if not _natural(q):
        raise ValueError("need a natural threshold index")
    stock = Row(f"{BASE:055b}"[::-1], -35, "10")
    _, (prefix,) = sample(stock, [(256*q+12, -35, 256*q+53)], backend="python")
    return next(i for i, b in enumerate(prefix) if int(b) != (i & 1))


def inspect(row, limit):
    """Read a whole active configuration from the present row only."""
    if not _natural(limit) or not limit:
        raise ValueError("need a positive search limit")
    if not row[-36]:
        return initial_read(row, limit)
    # Check successive fixed thresholds, scanning each cell at most once.
    i = 0
    for q in range(limit+1):
        stop = threshold(q)
        while i <= stop and row[i-35] == (i & 1):
            i += 1
        if i <= stop:
            break
    else:
        raise ValueError("no active phase in search range")
    origin = 256*q
    y = (q+1)//2
    if row[origin+4]:
        start = origin+20
        pc = "first" if not q else ("odd" if q % 2 else "even")
    elif row[origin+2]:
        start, pc = origin+22, "bump"
    else:
        return initial_read(row, limit)
    for d in range(limit+1):
        if row[start+d]:
            return pc, d//512, y
    raise ValueError("missing X head")


def _change(x, y, q, s):
    if not _natural(q) or not _natural(s) or y+q+s >= x:
        raise ValueError("need a strictly shorter post-switch count")
    return 512*y+256*q, 20+256*q+512*s


def switch(x, y, q, *, backend="auto", tail=""):
    """Read the two branches obtained by toggling one enabled X test."""
    row = seed(x, y, tail=tail)
    tick, site = _change(x, y, q, 0)
    if q % 2:
        raise ValueError("INC is offered on even phases")
    at = 256*q
    windows = [(tick+2, site+2, 1), (tick+34, at+32, 2), (tick+256, at+254, 2)]
    _, a = sample(row, windows, backend=backend)
    _, b = sample(row, windows[:2], backend=backend, flip=(tick, site))
    out = Switch(tick, site, int(a[0]), int(b[0]), int(a[1], 2), int(b[1], 2), int(a[2], 2))
    if out[2:] != (0, 1, (q//2+1) % 4, (q//2) % 4, out.written):
        raise AssertionError("wrong physical test or arithmetic write")
    return out


def replay(x, y, *, quiet=64, edit=None, tail="", backend="auto"):
    """Run both loops. An optional edit=(q,s) inserts an X head in the transfer."""
    row = seed(x, y, tail=tail)
    if not _natural(quiet):
        raise ValueError("need a natural quiet horizon")
    flip = None if edit is None else _change(x, y, *edit)
    residual = x-y if edit is None else sum(edit)
    limit = max(512*x, 512*y+1)
    start = min(-36, 18-limit)
    ticks = [512*i+p for i in range(min(x, y)+1) for p in (0, 1)]
    for q in range(residual+1):
        tick = 512*y+256*q
        if q:
            ticks.append(tick)
        if q < residual and not q % 2:
            ticks.append(tick+2)
    windows = [(t, start, 22+limit-start) for t in ticks]
    _, data = sample(row, windows, backend=backend, flip=flip)
    live, raw = [], []
    for t, word in zip(ticks, data):
        if flip and flip[0] == t:
            # The cone sampler reads a tick before applying its intervention.
            pos = flip[1]-start
            if word[pos] != "0":
                raise AssertionError("nonblank insertion site")
            word = word[:pos]+"1"+word[pos+1:]
        state = Row(word, start)
        live.append(Observation(t, *inspect(state, limit)))
        if t >= 512*y and t % 256 == 0:
            origin = t-512*y
            value = 2*state[origin-2]+state[origin-1]
            if value != ((origin//256+1)//2) % 4:
                raise AssertionError("unexpected physical register value")
            raw.append(value)
    expected = 512*x+7 if x < y else None
    through = expected if x < y else 512*y+256*residual+13+quiet
    _, hit = first(row, ALARM, through, backend=backend, site=SITE, flip=flip)
    if hit != expected:
        raise AssertionError("unexpected stationary report")
    return Result(hit, through, tuple(live), tuple(raw))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--tail", default="")
    parser.add_argument("--quiet", type=int, default=64)
    parser.add_argument("--edit", type=int, nargs=2, metavar=("PHASE", "SHORTER_X"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
        for value in result.live:
            print(*value)
        print("Raw low pair", result.raw)
        print("First report", result.first, "checked through", result.checked_through)
    except ValueError as exc:
        parser.error(str(exc))
