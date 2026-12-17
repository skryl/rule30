"""Unscheduled arrival of either Elm marker at a common moving receiver."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import bits
from research.hidden_tile.cedar.hidden_tile_cedar import _stage, profile
from research.hidden_tile.elm.hidden_tile_elm import _wall
from research.hidden_tile.spruce.hidden_tile_spruce import band
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.fork.watch_head_fork import undo


def ray(n):
    return -1339-423*n


def delay(n, b):
    return 1152+369*n if b else 1455+470*n


def _panel(card, wall, backend):
    data = _stage(wall, 0)[3*12958:]
    return undo(7, data, "0003030", backend)+bits(card)


@lru_cache(maxsize=32)
def lower(card, next_card, n, backend="auto"):
    if n < 0 or (n+3) % 128:
        raise ValueError("expected a nonnegative index congruent to 125 modulo 128")
    if any(c not in ("00", "01", "10", "11") for c in (card, next_card)):
        raise ValueError("expected two binary cards")
    a = ray(n)
    border = "".join(str(stock(a, t+63)+2*stock(a+1, t+63)) for t in range(101))
    dormant = undo(delay(n, 1), bits(next_card)[:-1], border, backend)
    return _panel(card, dormant+_wall(-a), backend)


def install(card, next_card, n, selector=0, backend="auto"):
    if selector not in (0, 1):
        raise ValueError("expected a binary selector")
    data = lower(card, next_card, n, backend)
    return Row(data+str(int(selector))+"1", -len(data))


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    writer: int
    flips: tuple[tuple[int, int], ...]
    departed: int
    ray: int
    silent_ticks: int
    first_tick: int
    first_site: int
    next_selector: int
    next_value: int


def replay(card="01", next_card="01", n=125, selector=0, backend="auto", veto=None):
    row = install(card, next_card, n, selector, backend)
    b = int(card[selector])
    if veto is not None and (not b or veto not in ("writer", "child")):
        raise ValueError("veto requires an occupied writer or child")
    flips = (() if veto is None else
             ((8642, -7958),) if veto == "writer" else ((8740, -7865),))
    sent = b if not veto else 0
    windows = [(0, -14, 16), (7, -7, 1), (8642, -8696, 4340), (8642, -7966, 12)]
    expected = [bits(card)+str(selector)+"1", str(b), profile(b), band(5+2*b, 6)]
    if not b:
        windows.append((8648, -7960, 12))
        expected.append(band(8, 6))
    if b and veto != "writer":
        windows.append((8740, -7875, 19))
        expected.append(band(56, 9))
    windows.append((8740, -7865, 1))
    expected.append(str(int(b and veto != "writer")))
    windows.append((12965, -8695-18, 18+(16 if sent else 4)))
    expected.append(f"{24507:018b}"[::-1]+(f"{0xba07:016b}"[::-1] if sent else "0100"))
    a = ray(n)
    first = delay(n, sent)
    for u in range(first):
        windows.append((12965+u, -8695+a+u, 2))
        expected.append(str(stock(a, 63+u))+str(stock(a+1, 63+u)))
    t, j = 12965+first, -8695+a+first
    windows += [(t, j-13, 16), (t+7, j-6, 1)]
    expected += [bits(next_card)+str(1-sent)+"1", next_card[1-sent]]
    machine, actual = sample(row, windows, backend, flips=flips)
    for w, val, obs in zip(windows, expected, actual, strict=True):
        if val != obs:
            raise AssertionError(("physical mismatch", w, val[:40], obs[:40]))
    if stock(a, 63+first) != 1 or actual[-2][13] != "0":
        raise AssertionError("expected a falling departure from stock")
    return Result(machine, len(row.data), b, flips, sent, a, first, t, j, 1-sent, int(actual[-1]))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--card", default="01")
    p.add_argument("--next-card", default="01")
    p.add_argument("--index", type=int, default=125)
    p.add_argument("--selector", type=int, default=0)
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", choices=("writer", "child"))
    args = p.parse_args()
    print(replay(args.card, args.next_card, args.index, args.selector, args.backend, args.veto))
