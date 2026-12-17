"""Penta's generated third head feeds a returning three-label controller."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.switchback_fork import double_relay_bobbin_track_switchback_fork as fork
from research.flare.first.flare_first import step
from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import controls, issue
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.penta.bridge.penta_bridge import TICK, packed
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import geometry, station

ROUTE = "SF"+"S"*9+"C"
ROTATE = "S"*14+"A"+"S"*14
ENTRY = {0: 9, 3: 3, 6: 0}
TURN = {0: 3, 3: 9, 9: 0}
ORIGIN = -1862
SENSOR = ORIGIN+fork.SITE
GENERATED = (2776, 2749)
RAW = ("10", "01")


def check():
    """Check the extra transitions including the dormant contact bypass."""
    fork.check()
    for key, table, cost in ((ROUTE, ENTRY, 23043), (ROTATE, TURN, 22147)):
        if geometry((key,))[1] != cost:
            raise AssertionError((key, "duration"))
        for label, expected in table.items():
            if station((key,), label) != expected:
                raise AssertionError((key, label, expected))
    for k, label, expected in zip((fork.PREPARE, fork.FIRST, fork.SWAP, fork.SECOND,
                                   fork.SAVE), (9, 14, 10, 9, 11), (14, 10, 9, 8, 6)):
        if station((k,), label) != expected:
            raise AssertionError((k, label, expected))


def anchors(waits):
    """Fixed body dates relative to the beginning of reception."""
    t = fork.INITIAL
    for count in waits:
        if type(count) is not int or count < 0:
            raise ValueError("expected nonnegative integer waits")
        t += 23043+66441*count
        yield t
        t += fork.BLOCK


def past(raw):
    x = packed(raw)
    for _ in range(TICK):
        yield x & 3
        x = step(x)


@lru_cache(maxsize=3)
def controller(waits, backend="auto"):
    """All sites west of -8801. Input-independent boundary pair history."""
    check()
    dates = tuple(anchors(waits))
    if not dates:
        raise ValueError("at least one block is required")
    future = ""
    for count in reversed(waits):
        future = issue(fork._supply(fork.SAVE, future, backend), backend)
        for key in (fork.SECOND, fork.SWAP, fork.FIRST, fork.PREPARE):
            future = fork._supply(key, future, backend)
        for _ in range(3*count):
            future = fork._supply(ROTATE, future, backend)
        future = fork._supply(ROUTE, future, backend)
    lower = fork._supply(fork.SAVE, future, backend)
    suffix = preload(lower, 574, controls()[1][24:], backend)+word(fork.CUT, 798)
    if len(suffix) != dates[-1]+fork.BLOCK+224:
        raise AssertionError("wrong western support")
    return preload(suffix, TICK, tuple(past("10")), backend)


def board(raw, waits, backend="auto"):
    if raw not in RAW:
        raise ValueError("source must be 10 or 01")
    lower = controller(tuple(waits), backend)
    return Row(lower+word(packed(raw), 8803), -8801-len(lower))


@dataclass(frozen=True)
class Report:
    engine: str
    contacts: tuple
    hits: tuple
    through: int


def replay(raw, waits=(0, 0), flip=False, backend="auto"):
    """Check one physical trajectory, optionally flipping only the generated cell."""
    waits = tuple(waits)
    row = board(raw, waits, backend)
    dates = tuple(anchors(waits))
    stop = TICK+dates[-1]+fork.BLOCK+fork.SITE
    points = [(t, SENSOR, 1) for t in range(TICK, stop+1)]
    points.append((*GENERATED, 1))
    for u, site, size in ((0, 224, 1), (574, 0, max(WIDTHS)),
                          (fork.INITIAL, 0, max(WIDTHS))):
        points.append((TICK+u, ORIGIN+site, size))
    for i, t in enumerate(dates):
        points.extend((TICK+u, ORIGIN, max(WIDTHS))
                      for u in range(t-66441*waits[i], t, 22147))
        points.extend((TICK+t+u, ORIGIN, max(WIDTHS))
                      for u in (0, 18963, 39917, 60750, 82872, 96442, fork.BLOCK))
        points.extend((TICK+t+fork.DUE[v], ORIGIN+fork.SITES[v]-798, 799) for v in (0, 1))
    points.sort()
    engine, values = sample(row, points, backend, flip=GENERATED if flip else None)
    obs = {(t, j): x for (t, j, _), x in zip(points, values) if j != SENSOR}
    column = "".join(x for (_, j, _), x in zip(points, values) if j == SENSOR)
    hits = fork.detect(column)
    if hits != fork.detect(column, dense=True):
        raise AssertionError("sparse and dense signatures disagree")

    def label(t, i):
        if not obs[TICK+t, ORIGIN].startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("physical label", TICK+t, i, obs[TICK+t, ORIGIN]))

    bit = int(obs[GENERATED])
    v = int(obs[TICK, ORIGIN+224])
    if bit != RAW.index(raw) or v != bit ^ int(flip):
        raise AssertionError(("wrong relay", raw, bit, v, flip))
    label(574, (13, 6)[v])
    pending = 3*v
    contacts = [(TICK, ORIGIN+224, v)]
    expected = []
    for i, t in enumerate(dates):
        label(t-66441*waits[i]-23043, pending)
        mode = ENTRY[pending]
        for u in range(t-66441*waits[i], t, 22147):
            label(u, mode)
            mode = TURN[mode]
        label(t, mode)
        if mode == 9:
            for u, k in zip((18963, 39917, 60750, 82872, 96442), (14, 10, 9, 8, 11)):
                label(t+u, k)
            pending = 6
        else:
            v = mode//3
            expected.extend((t+fork.START[v], t+fork.START[v]+fork.DISTANCE[v]))
            for u in (18963, 39917):
                label(t+u, 6-v)
            for u in (60750, 82872):
                label(t+u, 5+v)
            tick, site = TICK+t+fork.DUE[v], ORIGIN+fork.SITES[v]
            port = obs[tick, site-798]
            if port[:-1] != word((fork.CUT5, fork.CUT)[v], 798):
                raise AssertionError(("port", tick, site))
            fresh = int(port[-1])
            label(t+96442, ((12, 10), (13, 6))[v][fresh])
            contacts.append((tick, site, fresh))
            pending = 3*fresh
        label(t+fork.BLOCK, pending)
    if tuple(expected) != hits:
        raise AssertionError(("extra or missing pulse", expected, hits))
    decoded = tuple((TICK+tick, ORIGIN+site, v) for _, v, tick, site in fork.decode(hits))
    if decoded != tuple((t, j, c[2]) for c, (t, j, _) in zip(contacts, contacts[1:])):
        raise AssertionError("the next pair must repeat the last raw answer")
    return Report(engine, tuple(contacts), tuple(TICK+t for t in hits), stop)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--waits", nargs="+", type=int, default=[0, 0])
    args = cli.parse_args()
    for raw in RAW:
        for toggle in (False, True):
            print(raw, "flip", toggle, replay(raw, args.waits, toggle, args.backend))


if __name__ == "__main__":
    main()
