"""A generated Queue mark selects an arbitrary sequence of literal binary lookups."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.crest_pivot.compass_bell_crest_pivot import MARKER, due
from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import bits, dock
from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.alder.hidden_tile_alder import _pulse, _stage
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.turn.hidden_tile_turn import packet
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

HANDOFF = 4852


def parse(word):
    if len(binary(word)) < 4 or len(word) % 2:
        raise ValueError("expected two tape bits, terminal pair, then zero or more pairs")
    return (*map(int, word[:4]), tuple(word[i:i+2] for i in range(4, len(word), 2)))


@lru_cache(maxsize=4)
def _west(l, r, cards):
    return _send(dock(5418 + 8*len(cards), l, r), cards)


def _send(data, cards):
    for c in reversed(cards):
        data = _inverse(data, 7, "0003030".ljust(17, "0")) + bits(c)
    entry = _inverse(data, 2, "11") + "1"
    return _inverse(entry, 4850, _pulse()+"3")


def load(word):
    a, b, l, r, cards = parse(word)
    data = _west(l, r, cards) + _stage(a, b)
    if len(data) != 1552636 + 2291*len(cards):
        raise AssertionError(("wrong extent", len(data)))
    return Row(data, -1493414-2204*len(cards), "01", WORDS[0])


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    states: str
    date: int
    contact: tuple[int, int, int]
    first: int | None
    flips: tuple[tuple[int, int], ...]


def replay(word, backend="auto", veto=None):
    a, b, l, r, cards = parse(word)
    if veto not in (None, "writer", "child") or veto and not b:
        raise ValueError("choose an occupied writer or child")
    row = load(word)
    k = len(cards)
    h = 54233 + 87*k
    date = 373345 + 551*k
    flips = ()
    if veto == "writer":
        flips = (((6, 2)[a], h+(72, 71)[a]),)
    if veto == "child":
        flips = (((790, 786)[a], h+849),)
    states = str(b if not veto else 0)
    windows = []
    expected = []
    for i, c in enumerate(cards):
        windows.append((HANDOFF+7*i, h+1-7*i-14, 15))
        expected.append(bits(c)+states[-1])
        states += c[int(states[-1])]
    windows.append((HANDOFF+7*k, h+1-7*k-137, 138))
    expected.append(packet("I")+states[-1])
    windows.extend((date, j, 1) for j in (-28, -21, -9))
    machine, values = sample(row, windows, backend, flips=flips)
    sel = int(states[-1])
    contact = tuple(map(int, values[-3:]))
    if values[:-3] != expected or contact != (1-l, r, sel):
        raise AssertionError(("wrong physical selector", values, expected))
    _, hit = first(row, MARKER, date+32, backend, site=-14, flips=flips)
    want = date+due(l, r, sel, 0) if (l, r)[sel] else None
    if hit != want:
        raise AssertionError(("wrong alarm", hit, want))
    if hit is None:
        lock = sample(row, [(date+32, -32, 19)], backend, flips=flips)[1][0]
        if lock != "10"*9+"1":
            raise AssertionError(("missing lock", lock))
    return Result(machine, len(row.data), states, date, contact, hit, flips)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="0101100110")
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", choices=("writer", "child"))
    print(replay(**vars(p.parse_args())))
