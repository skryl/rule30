"""Probe one unguarded Rule 30 site and predict the next contact from a pulse."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import controls, issue
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import PROBES, pattern
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE, starts
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, geometry, station

ASK, QUIET, RING = 6, 8, 4
HOLD, POLL, REST, DUAL = (QUIET, RING), (ASK, ASK), (ASK, QUIET), (RING, ASK)
MODES = {"hold": HOLD, "poll": POLL, "rest": REST, "dual": DUAL}
SCRIPT = {
    (4, 4): "ASASFSSSFSSSASSSSSSSSSSS",
    (4, 6): "FFSSSSSSSSSSSSSFSSAFSSSS",
    (4, 8): "SFFSSSSSSSSSSSFFSSSSFSSS",
    (6, 4): "ASASFSSSSSSSSFSSSASSSSSS",
    (6, 6): "SASSSSSSSSSFFSSSSSSASSSF",
    (6, 8): "ASSSSSFSSFSSSSSSSSSFSSSA",
    (8, 4): "SSASSSSFASASSSSSSSSSFSSS",
    (8, 6): "FASSSSSASSSFSSSSSSSSFSSS",
    (8, 8): "SSSSFSSSSSSSSFSSSFSFFSSS",
}
CUT = int("1a322635b71c4d0c1b6bc5580a6829c189c1cafac3c39461cc85255e216fb9c4e209"
          "cffc9d5d5de780fa80f2537a403e280b9e449483b156b228b9222cb060979d604195"
          "8066c25c4552801043ea4baa1417f9e758822670c48003ef0b00ddf263c62b66", 16)
PIN, SLOT, INITIAL = 224, 43416, 30420
LENGTH = 395*17+29


def table(key):
    """Check all four used bridge entrances, including the two bypasses."""
    script = (SCRIPT[key],)
    if geometry(script) != (2353, 29846):
        raise AssertionError("the physical clock changed")
    labels = tuple(station(script, i) for i in (13, 6, 11, 5))
    if labels != (QUIET, RING, *key):
        raise AssertionError((key, labels))
    return labels


def detect(column, dense=False):
    """All complete matches from one column. No clock or register needed."""
    if dense:
        target = pattern()[:LENGTH]
        return tuple(t for t in starts(column) if column.startswith(target, t))
    return tuple(t for t in starts(column) if t+LENGTH <= len(column)
                 and all(column[t+j] == "1" for j in PROBES[:17]))


def _bridge(key, future, backend):
    row = board((SCRIPT[key],), 0, future, backend=backend)
    return row.data[:-WIDTHS[0]]


@lru_cache(maxsize=8)
def west(key, slots, backend="auto"):
    """Finite suffix of the same infinite half-line for every number of slots."""
    if slots < 0:
        raise ValueError("negative slot count")
    table(key)
    future = ""
    for _ in range(slots):
        future = issue(_bridge(key, future, backend), backend)
    tail = preload(_bridge(key, future, backend), 574, controls()[1][24:], backend)
    bits = tail+word(CUT, 798)
    if len(bits) != INITIAL+SLOT*slots+PIN:
        raise AssertionError("wrong western support")
    return bits


def seed(key, bit, slots, *, east="", right="0", backend="auto"):
    """Cut at the actual first contact, with an entirely unconstrained east."""
    if bit not in (0, 1):
        raise ValueError("expected one bit")
    bits = west(key, slots, backend)
    return Row(bits+str(int(bit))+east, PIN-len(bits), right=right)


def schedule(key, samples):
    """Sample at every slot boundary. Only replies while asking affect control."""
    state = ASK
    for i, bit in enumerate(samples):
        if bit not in (0, 1):
            raise ValueError("expected one bit")
        answer = (13, 6)[bit] if state == ASK else {RING: 5, QUIET: 11}[state]
        after = (QUIET, RING)[bit] if state == ASK else key[state == RING]
        yield i*SLOT, state, bit, answer, after
        state = after


@dataclass(frozen=True)
class Report:
    backend: str
    contacts: tuple
    hits: tuple
    candidates: int
    through: int


def replay(key=DUAL, bit=1, slots=3, *, east="", right="0", flip=None, backend="auto"):
    """Run a single exact cone and compare every complete detector start.

    An optional site-224 edit is applied after reading the indicated tick.
    Refuse edits outside the contacts certified by the run itself.
    """
    if slots < 1:
        raise ValueError("at least one slot is needed")
    row = seed(key, bit, slots, east=east, right=right, backend=backend)
    end = INITIAL+slots*SLOT
    trace_end = end+SITE
    points = [(t, SITE, 1) for t in range(trace_end+1)]
    for i in range(slots+1):
        t = i*SLOT
        points.extend(((t, PIN, 1), (t+574, 0, max(WIDTHS)),
                       (t+INITIAL, 0, max(WIDTHS))))
    if flip is not None and (flip < 0 or flip % SLOT or flip > slots*SLOT):
        raise ValueError("edit must be at a sampled slot")
    # Check the 798-cell part of the exposed west at every restored port.
    if slots >= 2:
        points.extend((t, -574, 798) for t in range(2*SLOT, slots*SLOT+1, SLOT))
    points.sort()
    engine, values = sample(row, points, backend, flip=None if flip is None else (flip, PIN))
    column = "".join(v for (_, j, _), v in zip(points, values) if j == SITE)
    obs = {(t, j): v for (t, j, _), v in zip(points, values) if j != SITE}
    samples = [int(obs[t, PIN]) ^ int(t == flip) for t in range(0, slots*SLOT+1, SLOT)]
    contacts, expected = [], []
    through = len(column)-LENGTH
    for t, state, b, answer, after in schedule(key, samples):
        if state == ASK:
            contacts.append((t, b))
            if t and obs[t, -574] != word(CUT, 798):
                raise AssertionError(("port failed to return", t))
        elif t == flip:
            raise ValueError("cannot steer a bypass")
        if state == RING and t+2683 <= through:
            expected.append(t+2683)
        for u, label in ((t+574, answer), (t+INITIAL, after)):
            if not obs[u, 0].startswith(word(PHASES[label], WIDTHS[label])):
                raise AssertionError(("label", u, label, obs[u, 0]))
    hits = detect(column)
    if hits != tuple(expected) or hits != detect(column, dense=True):
        raise AssertionError(("column", hits, expected))
    return Report(engine, tuple(contacts), hits, len(starts(column)), through)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--mode", choices=MODES, default="dual")
    cli.add_argument("--bit", type=int, choices=(0, 1), default=1)
    cli.add_argument("--slots", type=int, default=3)
    cli.add_argument("--east", default="")
    cli.add_argument("--right", default="0")
    cli.add_argument("--flip", type=int)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(MODES[args.mode], args.bit, args.slots, east=args.east,
                 right=args.right, flip=args.flip, backend=args.backend))
