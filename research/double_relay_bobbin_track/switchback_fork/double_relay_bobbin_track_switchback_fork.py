"""Two raw Rule 30 pins selected by the previous answer after growing waits."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.switchback.double_relay_bobbin_track_switchback import CUT, LENGTH, detect
from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import controls, issue
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, geometry, station


PREPARE = "S"*13
FIRST = "C"+"S"*10
SWAP = "SSASSSSSSSS"
SECOND = "C"+"S"*26
SAVE = "SSSSSASFSSSSFSSSSSFSSSS"
HOLD = "SSSSSSF"
COST = {PREPARE: 18963, FIRST: 20954, SWAP: 20833,
        SECOND: 22122, SAVE: 27757, HOLD: 20541}
CUT5 = int("1c939059190ebdecda737d37c3a3625c1c00d5cd94cccba454fc47ba3a6f0483cbda"
           "4640729635174016995b63332b254e0b6283077e1f22f98bdf1a5c4c8ab5576b10ce"
           "abfe2d1877ffec867a497495a12df0f6d1e8ff3af8f099baad26aab9cca3a7f8", 16)
SITES = (202, 224)
DUE = (95846, 95868)
START = (62859, 21072)
DISTANCE = (22122, 20954)
BLOCK = 124199
INITIAL = 28331


def check():
    """Check every bridge action, including both branches at each input."""
    actions = {
        PREPARE: {0: 6, 3: 5},
        FIRST: {5: 5, 6: 6},
        SWAP: {5: 6, 6: 5},
        SECOND: {5: 5, 6: 6},
        SAVE: {12: 0, 13: 0, 10: 3, 6: 3},
        HOLD: {0: 3, 3: 0},
    }
    for key, table in actions.items():
        if geometry((key,))[1] != COST[key]:
            raise AssertionError(("duration", key))
        for label, expected in table.items():
            if station((key,), label) != expected:
                raise AssertionError(("transition", key, label))
    if sum(COST.values())-COST[HOLD]+13570 != BLOCK:
        raise AssertionError("duration")


def decode(hits):
    """Start time, decoded bit, upcoming query time and site from pulse pairs only."""
    hits = set(hits)
    return tuple((t, v, t+DUE[v]-START[v], SITES[v])
                 for t in sorted(hits) for v in (0, 1) if t+DISTANCE[v] in hits)


def anchors(waits):
    """The base of each round, independent of all data."""
    t = INITIAL
    for count in waits:
        if type(count) is not int or count < 0:
            raise ValueError("expected nonnegative integer waits")
        t += 2*COST[HOLD]*count
        yield t
        t += BLOCK


def _supply(key, future, backend):
    return board((key,), 0, future, backend=backend).data[:-WIDTHS[0]]


@lru_cache(maxsize=4)
def west(waits, backend="auto"):
    """Prefix of the schedule read backwards into an exact finite light cone."""
    check()
    end = INITIAL
    for t in anchors(waits):
        end = t+BLOCK
    future = ""
    for count in reversed(waits):
        future = issue(_supply(SAVE, future, backend), backend)
        for key in (SECOND, SWAP, FIRST, PREPARE):
            future = _supply(key, future, backend)
        for _ in range(2*count):
            future = _supply(HOLD, future, backend)
    lower = _supply(SAVE, future, backend)
    bits = preload(lower, 574, controls()[1][24:], backend)+word(CUT, 798)
    if len(bits) != end+224:
        raise AssertionError("wrong western support")
    return bits


def seed(waits, bit, *, east="", right="0", backend="auto"):
    if bit not in (0, 1):
        raise ValueError("expected one bit")
    bits = west(tuple(waits), backend)
    return Row(bits+str(int(bit))+east, 224-len(bits), right=right)


@dataclass(frozen=True)
class Report:
    backend: str
    contacts: tuple
    hits: tuple
    through: int


def replay(bit=1, waits=(0, 1), *, east="", right="0", edits=(), backend="auto"):
    """Single-cone replay with optional raw flips on exposed input cells only."""
    waits, edits = tuple(waits), tuple(edits)
    dates = tuple(anchors(waits))
    if not dates or len(set(edits)) != len(edits):
        raise ValueError("expected at least one round and no duplicated edits")
    row = seed(waits, bit, east=east, right=right, backend=backend)
    stop = dates[-1]+BLOCK+SITE
    points = [(t, SITE, 1) for t in range(stop+1)]
    points.extend(((0, 224, 1), (574, 0, max(WIDTHS)), (INITIAL, 0, max(WIDTHS))))
    for i, t in enumerate(dates):
        points.extend((u, 0, max(WIDTHS))
                      for u in range(t-2*COST[HOLD]*waits[i], t, COST[HOLD]))
        points.extend((t+u, 0, max(WIDTHS))
                      for u in (0, 18963, 39917, 60750, 82872, 96442, BLOCK))
        points.extend((t+DUE[v], SITES[v]-798, 799) for v in (0, 1))
    points.sort()
    engine, values = sample(row, points, backend, flips=edits)
    obs = {(t, j): v for (t, j, _), v in zip(points, values) if j != SITE}
    column = "".join(v for (_, j, _), v in zip(points, values) if j == SITE)
    hits = detect(column)
    if hits != detect(column, dense=True):
        raise AssertionError("sparse and dense signatures disagree")

    def label(t, i):
        if not obs[t, 0].startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("physical label", t, i, obs[t, 0]))

    v = int(obs[0, 224]) ^ int((0, 224) in edits)
    label(574, (13, 6)[v])
    label(INITIAL, 3*v)
    contacts = [(0, 224, v)]
    expected = []
    for i, t in enumerate(dates):
        for k in range(1, 2*waits[i]+1):
            label(t-COST[HOLD]*k, 3*(v ^ (k % 2)))
        expected.extend((t+START[v], t+START[v]+DISTANCE[v]))
        label(t, 3*v)
        for u in (18963, 39917):
            label(t+u, 6-v)
        for u in (60750, 82872):
            label(t+u, 5+v)
        tick, site = t+DUE[v], SITES[v]
        port = obs[tick, site-798]
        if port[:-1] != word((CUT5, CUT)[v], 798):
            raise AssertionError(("port", tick, site))
        fresh = int(port[-1]) ^ int((tick, site) in edits)
        label(t+96442, ((12, 10), (13, 6))[v][fresh])
        label(t+BLOCK, 3*fresh)
        contacts.append((tick, site, fresh))
        v = fresh
    if not set(edits).issubset((t, j) for t, j, _ in contacts):
        raise ValueError("an edit missed the live pin")
    if hits != tuple(expected):
        raise AssertionError(("detector starts", hits, expected))
    decoded = tuple((u, j) for _, _, u, j in decode(hits))
    if decoded != tuple((u, j) for u, j, _ in contacts[1:]):
        raise AssertionError(("self timing", decoded, contacts))
    return Report(engine, tuple(contacts), hits, len(column)-LENGTH)


def _flip(s):
    t, j = s.split(",")
    return int(t), int(j)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--bit", type=int, default=1, choices=(0, 1))
    cli.add_argument("--waits", type=int, nargs="+", default=[0, 1])
    cli.add_argument("--east", default="")
    cli.add_argument("--right", default="0")
    cli.add_argument("--flip", type=_flip, action="append", default=[], metavar="TICK,SITE")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    result = replay(args.bit, args.waits, east=args.east, right=args.right,
                    edits=args.flip, backend=args.backend)
    print(result)
    print("Pulse-pair interpretations", decode(result.hits))
