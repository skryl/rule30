"""Replay the record-token alarm for bounded far access using raw cells."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG
from research.coupler.stripe_select.coupler_stripe_rise_offset import (
    PERIOD, frames, depth, patch, require_runner,
)
from research.general.orbits.orbits import rays, sample


@dataclass(frozen=True)
class Contact:
    launch: int
    tick: int
    site: int
    alarm: bool

    @property
    def marker(self):
        return self.tick-self.site


def clocks(row, through, backend):
    """Check the far stamp on every positive tick in the finite replay."""
    engine, matches = rays(row, TAG, through, backend, site=3)
    requests = [(s, s-13, 11) for s in matches if s]
    if not requests:
        return engine, []
    _, fields = sample(row, requests, backend)
    return engine, [s for (s, _, _), word in zip(requests, fields)
                    if all(word[13-d] == "0" for d in (3, 5, 10, 12, 13))]


def follow(flags, horizon):
    """Read pairs in temporal order. The record token starts at site -14.

    This is a sparse event replay. offset represents the eastbound
    token's position relative to t. Launch labels identify flags for
    tracing. Contact uses only position, orientation and two cells.
    """
    if horizon < 1:
        raise ValueError("use a positive horizon")
    events = []
    for s, pairs in flags.items():
        if s <= 0:
            raise ValueError("launches start at positive ticks")
        for d, pair in enumerate(pairs[:horizon]):
            if pair not in ("00", "01", "10", "11"):
                raise ValueError("invalid pair")
            events.append((s+d, s-d, s, pair))
            if pair != "11":
                break
        else:
            raise AssertionError(("increase the flag horizon", s))
    offset, side = -14, 0
    riding = None
    result = []
    for t, i, s, pair in sorted(events):
        if riding is None and i+side == t+offset:
            if pair == "11" or (side and pair[1] == "1"):
                riding = s
            elif int(pair[1]) == 1-side:
                result.append(Contact(s, t, i+side, True))
        if riding == s and pair != "11":
            side = 1-int(pair[1])
            offset = i+side-t
            result.append(Contact(s, t, i+side, False))
            riding = None
    return result


def predicted(row, count, width):
    """Independent finite check from all bits of the moving launch window."""
    maximum = 14
    result = []
    for n, value in enumerate(frames(row, count, width)[1:], 1):
        marker = depth(value, width)
        if marker is None:
            raise AssertionError("increase the launch width")
        if marker < maximum:
            continue
        t = n*PERIOD+(marker+1)//2
        result.append(Contact(n*PERIOD, t, t-marker, marker == maximum))
        maximum = marker
    return result


def replay(row, count=10, horizon=48, backend="auto"):
    if count < 1 or horizon < 8:
        raise ValueError("supply a positive clock count and at least eight flag steps")
    require_runner(backend)
    engine, starts = clocks(row, PERIOD*count, backend)
    if starts != list(range(PERIOD, PERIOD*count+1, PERIOD)):
        raise AssertionError(("wrong clock matches", starts))
    requests = sorted((s+d, s-d, 2) for s in starts for d in range(horizon))
    _, words = sample(row, requests, backend)
    data = dict(zip(requests, words))
    flags = {s: [data[s+d, s-d, 2] for d in range(horizon)] for s in starts}
    actual = follow(flags, horizon)
    expected = predicted(row, count, 2*horizon)
    if actual != expected:
        raise AssertionError(("token disagrees with launch bits", actual, expected))
    return engine, actual


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=10)
    parser.add_argument("--horizon", type=int, default=48)
    parser.add_argument("--backend", default="auto")
    opt = parser.parse_args()
    for edits in ((), (15,), (17,), (18,), (18, 19), (20,)):
        engine, visits = replay(patch(*edits), opt.count, opt.horizon, opt.backend)
        print(engine, edits, [(v.launch//PERIOD, v.marker, v.tick, v.alarm) for v in visits])
