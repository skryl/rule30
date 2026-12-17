"""Direct all-tick checks of the retuned two-sample receiver."""

from functools import lru_cache

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import command
from research.double_relay_bobbin_track.solo_fence.double_relay_bobbin_track_solo_fence import (
    Board, Flight, SITE, SOURCE, Trace, _pilot, control,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def assemble(east, stages, prefix="", *, announce=False):
    """Pilot, retuning at the last sample, and a 2k-cell western control."""
    start = len(prefix)
    flights = []
    for margin, hops in stages:
        if margin < 1 or hops < 2:
            raise ValueError("expected a positive pilot and at least two hops")
        depth = len(prefix) + margin - 1
        tick = depth + hops
        prefix, _ = _pilot(prefix, east, depth, tick)
        # For the new pilot this same depth is phase zero.
        prefix, pins = _pilot(prefix[:-1], east, depth, tick)
        prefix += control(tick, hops, pins, announce=announce)[:-1]
        flights.append(Flight(tick, hops, pins))
    if not flights:
        raise ValueError("no flights")
    prefix, _ = _pilot(prefix, east, len(prefix) + 1, len(prefix) + 2)
    return Board(Row(prefix[::-1] + east, SITE + 1 - len(prefix)),
                 tuple(flights), len(prefix) - 1, start)


def replay(board, flip=None, backend="auto"):
    if flip is not None and flip not in range(len(board.flights)):
        raise ValueError("unknown intervention")
    windows = [(t, SITE, 1) for t in range(board.through + 1)]
    for f in board.flights:
        windows.extend((f.tick + j, f.site - j - 1, 2) for j in range(f.hops + 1))
    windows.sort()
    edit = None if flip is None else (board.flights[flip].tick, board.flights[flip].site)
    _, raw = sample(board.row, windows, backend, flip=edit)
    column = "".join(v for v in raw if len(v) == 1)
    hits = tuple(i for i in range(board.through) if column[i:i + 2] == "00")
    path = iter(v for v in raw if len(v) == 2)
    launches, turns = [], []
    for n, f in enumerate(board.flights):
        edges = [next(path) for _ in range(f.hops + 1)]
        bits = [int(v[1]) for v in edges]
        bits[0] ^= n == flip  # the sampler records just before an edit
        if flip is None or n <= flip:
            if any(v[0] != "0" for v in edges[:-1]) or bits[0] == bits[-1]:
                raise AssertionError("failed launch path")
        launches.append(bits[0])
        turns.append(sum(a != b for a, b in zip(bits, bits[1:])))
    upto = len(launches) if flip is None else flip + 1
    expected = tuple(board.flights[j].receipt - 1 for j in range(upto) if launches[j])
    end = board.flights[upto - 1].receipt - 1
    if tuple(t for t in hits if t >= board.start and (flip is None or t <= end)) != expected:
        raise AssertionError("wrong pair verdict")
    return Trace(column, hits, tuple(launches), tuple(turns))


@lru_cache(maxsize=4)
def generated(word, *, announce=False):
    """Use an earlier whole-cycle copy of the rank-two launch."""
    if word not in ("1", "10"):
        raise ValueError("expected 1 or 10")
    east = "000" + word.ljust(2, "1")
    current = list(SOURCE.states(word, 2))[-1][1]
    # With a blank header from 38, P=1 suffices.
    prefix, _ = _pilot("", east, 300, 301)
    pilot = Row(prefix[::-1] + east, SITE - 300)
    old = command(pilot, 1, 2, current)
    depth = SITE - old.tap
    retuned, _ = _pilot(prefix[:depth], east, 300, 301)
    updated = Row(retuned[::-1] + east, SITE - 300)
    new = command(updated, 1, 2, current)
    if new.tap != old.tap or depth % 10 != 9 or updated[new.tap] == pilot[old.tap]:
        raise AssertionError("retuning did not exercise the low pilot case")
    tick = 128 * (body(current) // 2 + 2 + updated[new.tap])
    if (new.tick - tick) % 256 or new.raw != int(current[0]):
        raise AssertionError("wrong short copy")
    board = assemble(east, ((depth + 1, tick - depth),), announce=announce)
    upper = len(east) + depth + 1
    if board.row.data[-upper:] != updated.data[-upper:]:
        raise AssertionError("changed tap")
    return current, old, new, board


if __name__ == "__main__":
    for w in ("1", "10"):
        q, prior, current, b = generated(w)
        f = b.flights[0]
        for intervention in (None, 0):
            r = replay(b, intervention)
            print(w, q, prior.tap, current.tap, f.tick, f.site, f.receipt,
                  intervention, r.launches, r.changes, r.hits)
