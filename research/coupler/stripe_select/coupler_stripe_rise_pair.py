"""Compare far scans one probe at a time on unmodified Rule 30 rows."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_rise_offset import (
    PERIOD, frames, depth, patch, require_runner,
)
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Round:
    first: int
    second: int
    marker: int
    verdict: str
    reply: int
    restart: int | None


def wait(width, elapsed, odd):
    """First beat of the requested parity strictly after the reply."""
    if width <= 0 or elapsed < 0:
        raise ValueError("use a positive width and nonnegative delay")
    t = 0
    parity = False
    while True:
        t += 2*width
        parity = not parity
        if parity == odd and t > elapsed:
            return t


def double(width):
    """Event times for the overtaking construction, measured in the moving frame."""
    if width <= 0 or width % 2:
        raise ValueError("doubling requires a positive even width")
    catch = width//2
    gap = width-catch
    # The slow pulse gains one cell every third tick until it meets the reflector.
    meet = catch + 3*gap
    if meet != width + 2*gap:
        raise AssertionError("reflector did not meet the slow pulse")
    return meet, meet+meet


def verdict(on, pair, side):
    if not on:
        return "first"
    if pair == "11" or (side and pair[1] == "1"):
        return "second"
    if (pair[1] == "0") == side:
        return "tie"
    return "first"


def observe(pairs):
    """Only the probes' pairs affect the decisions. Dates are for tracing."""
    result = []
    s = PERIOD
    width = PERIOD//2
    while s in pairs:
        for k, bits in enumerate(pairs[s]):
            if bits != "11":
                break
        else:
            raise AssertionError("increase the first probe's horizon")
        if k == 0:
            raise AssertionError("invalid launch")
        old = bits[1] == "0"
        t = s+wait(width, 3*k, True)
        if t not in pairs:
            break
        if len(pairs[t]) <= k:
            raise AssertionError("second probe did not reach the stored mark")
        on = True
        for raw in pairs[t][:k]:
            on = on and raw == "11"
        choice = verdict(on, pairs[t][k], old)
        restart = None
        if choice != "tie":
            start = t+wait(width, 3*k, choice == "first")
            width, elapsed = double(width)
            restart = start+elapsed
        result.append(Round(s, t, 2*k-int(old), choice, t+3*k, restart))
        if restart is None:
            break
        s = restart
    return result


def predict(row, count, horizon):
    """Independent check using initial launch depths and modular arithmetic."""
    width = 2*horizon
    markers = [depth(f, width) for f in frames(row, count, width)]
    s, stride = 1, 1
    result = []
    while s <= count:
        marker = markers[s]
        if marker is None:
            raise AssertionError("increase the launch width")
        k = (marker+1)//2
        elapsed = 3*k//(stride*PERIOD)
        t = s+(elapsed+1+elapsed%2)*stride
        if t > count:
            break
        d = markers[t]
        if d is None or d > marker:
            choice = "second"
        else:
            choice = "first" if d < marker else "tie"
        restart = None
        if choice != "tie":
            delta = elapsed+1
            if (delta%2 == 1) != (choice == "first"):
                delta += 1
            restart = (t+(delta+2)*stride)*PERIOD
        result.append(Round(s*PERIOD, t*PERIOD, marker, choice, t*PERIOD+3*k, restart))
        if restart is None:
            break
        s, stride = restart//PERIOD, 2*stride
    return result


def replay(row, count=40, horizon=32, backend="auto"):
    if count < 2 or not 8 <= horizon < PERIOD:
        raise ValueError("use two or more clocks and 8 to 131071 steps")
    require_runner(backend)
    starts = range(PERIOD, (count+1)*PERIOD, PERIOD)
    windows = [(s+u, s-u, 2) for s in starts for u in range(horizon+1)]
    engine, words = sample(row, windows, backend)
    it = iter(words)
    pairs = {s: [next(it) for _ in range(horizon+1)] for s in starts}
    actual = observe(pairs)
    expected = predict(row, count, horizon)
    if actual != expected:
        raise AssertionError((actual, expected))
    return engine, actual


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=40)
    parser.add_argument("--horizon", type=int, default=32)
    parser.add_argument("--backend", default="auto")
    opt = parser.parse_args()
    for edits in ((), (15,), (17,), (18,), (18, 19), (20,), (21,)):
        engine, trace = replay(patch(*edits), opt.count, opt.horizon, opt.backend)
        print(engine, edits, [(e.first//PERIOD, e.second//PERIOD, e.marker,
                               e.verdict, e.reply) for e in trace], flush=True)
