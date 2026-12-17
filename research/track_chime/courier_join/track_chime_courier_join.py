"""Replay the moving five-cell relay handing one raw bit to a recurring Trio receiver.

The demo omits the slow padding on the courier. It uses the full stationary
transition at the end, and the beginning of the next normal Trio slot.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, compile as bridge
from research.tag_relay_apex.overview.tag_relay_apex_return import tape
from research.track_chime.beat.track_chime_beat import SLOT, START, WAITS, _wait, gate, outcome
from research.track_chime.courier.track_chime_courier import approach, period, skew
from research.track_chime.trio.track_chime_trio import encode, parameters, table

EPOCH = SLOT-gate.ARRIVAL
DELAY = 5138022822*SLOT+START


@lru_cache(maxsize=1)
def prepare(hops, backend):
    # Slot 67 is the second half of a phase-26 block.
    future = gate.issue("01010110110", backend)
    y = future
    for k in reversed(WAITS):
        y = _wait(k, y, backend)
    script = bridge(table(*parameters(67)))
    lower = board(script, 0, y, backend=backend).data[:-WIDTHS[0]]
    result = approach(lower, backend)
    for _ in range(hops):
        result = approach(skew(tape((9, 131), result, backend), backend), backend)
    if len(result) != 160+EPOCH+len(future)+(period(0)+1)*hops:
        raise AssertionError("geometry")
    return result, future


def replay(b, hops=1, east="", *, backend="auto"):
    if b not in (0, 1) or hops < 0:
        raise ValueError("expected a bit and nonnegative hop count")
    west, future = prepare(hops, backend)
    row = Row(west+"0110"+str(b)+east, 160+hops-len(west))
    t = period(0)*hops
    j = gate.HIGH if b else gate.LOW
    i = encode(2, b)
    h = outcome(i, False)
    checks = [(period(0)*r, 160+hops-r, "0110"+str(b)) for r in range(hops+1)]
    checks += [(t+482, 0, word(PHASES[j], WIDTHS[j])),
               (t+EPOCH, -len(future), future+word(PHASES[i], WIDTHS[i])),
               (t+EPOCH+5, SITE, "1"), (t+EPOCH+6, SITE, "1"),
               (t+EPOCH+gate.ARRIVAL, gate.PORT, "1"),
               (t+EPOCH+gate.PERIOD, 0, word(PHASES[h], WIDTHS[h]))]
    engine, readings = sample(row, [(t, x, len(w)) for t, x, w in checks], backend)
    for (tick, x, w), actual in zip(checks, readings):
        if actual != w:
            raise AssertionError((tick, x, w[:80], actual[:80]))
    return engine, t+EPOCH, i, h


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--hops", type=int, default=1)
    args = parser.parse_args()
    for bit in (0, 1):
        print("input", bit, "backend, epoch, Trio label and next gate label",
              replay(bit, args.hops))
