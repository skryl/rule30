"""Periodic Diagonal receiver with a physical alternating bit at 11 and 20.

Every even turn listens. Every odd turn hands off the next state and
announces a match, if one just completed. The data need no clock input.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay_bobbin_track.seven_wheel.double_relay_bobbin_track_seven_wheel import (
    ARRIVAL, BYPASS, INVERSE, MARK, OPEN, PERIOD, PORT, SLOT,
    _prefix, issue, offset, tag,
)
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import LENGTH, PROBES, SITE, pattern
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, board, compile as bridge


LABELS = (6, 5, 8, 9, 4)
PAIR = (0, 1)


def advance(code, phase, state, bit):
    if state >= 2:
        return int(state == 3)
    if not bit:
        return 2+state
    if state == 1 and phase == code[1]:
        return 4
    return 3 if phase == code[0] else 2


def table(code, phase):
    if len(code) != 2 or code[0] == code[1] or not all(0 <= v < 7 for v in code):
        raise ValueError("need two distinct phases modulo seven")
    result = [INVERSE[LABELS[0]]]*16
    for state, i in enumerate(LABELS):
        branches = OPEN[i] if i in OPEN else (BYPASS[i],)*2
        for bit, j in enumerate(branches):
            out = advance(code, phase, state, bit)
            result[j] = INVERSE[LABELS[out]]
    return tuple(result)


@lru_cache(maxsize=3)
def west(code, n, turns, backend):
    future = board(bridge(table(code, (n+turns)*SLOT % 7)), 0, backend=backend)
    lower = issue(future.data[:-WIDTHS[0]][-(2109+LENGTH-SITE):], backend)
    for m in reversed(range(n, n+turns)):
        lower = _prefix(table(code, m*SLOT % 7), lower, backend)
    return lower


def replay(high=True, *, code=PAIR, n=0, state=0, turns=3, tail="", backend="auto"):
    """Replay an unedited orbit and check every state, gate and alarm."""
    if turns <= 0 or n < 0 or state not in range(5):
        raise ValueError("invalid checkpoint, turn or duration")
    lower = west(code, n, turns, backend)
    i = LABELS[state]
    row = Row(lower+word(PHASES[i], WIDTHS[i])+tag(i, high)+tail, -len(lower))
    probes = tuple(range(7)) + PROBES
    points = []
    for m in range(turns+1):
        t = m*SLOT
        points += [(t, 0, max(WIDTHS))]
        points += [(t+ARRIVAL+offset(j), PORT+offset(j), 1) for j in OPEN]
        points += [(t+PERIOD, 0, max(WIDTHS)), (t+PERIOD+7, 17, 1), (t+PERIOD+8, 17, 1)]
        points += [(t+MARK+k, SITE, 1) for k in probes]
        if m < turns:
            points.append((t+PERIOD+FULL_COST, 0, max(WIDTHS)))
    engine, values = sample(row, points, backend)
    raw = iter(values)
    trace = []
    for m in range(turns+1):
        phase = (n+m)*SLOT % 7
        i = LABELS[state]
        checkpoint = next(raw)
        if checkpoint[11] != checkpoint[20] or int(checkpoint[11]) != (state >= 2):
            raise AssertionError(("oscillator", m, checkpoint))
        if not checkpoint.startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("checkpoint", m, state))
        contacts = {j: next(raw) for j in OPEN}
        packet, data, enable = next(raw), next(raw), next(raw)
        if i in OPEN and (contacts[i] != data or (m == 0 and int(data) != high)):
            raise AssertionError(("request", m, contacts, data))
        if int(enable) != (i in OPEN) or (i in BYPASS and data != "0"):
            raise AssertionError(("enable", m, data, enable))
        j = OPEN[i][int(data)] if i in OPEN else BYPASS[i]
        if not packet.startswith(word(PHASES[j], WIDTHS[j])):
            raise AssertionError(("gate", m, i, j))
        bits = [next(raw) for _ in probes]
        alarm = all(b == pattern()[k] for b, k in zip(bits, probes))
        if alarm != (state == 4):
            raise AssertionError(("alarm", m, state, alarm))
        trace.append((phase, state, i, data+enable, alarm))
        if m < turns:
            end = table(code, phase)[j]
            if not next(raw).startswith(word(PHASES[end], WIDTHS[end])):
                raise AssertionError(("bridge", m, end))
            state = advance(code, phase, state, int(data))
    return engine, trace


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--raw", action="store_true")
    args = ap.parse_args()
    if args.raw:
        for high in (True, False):
            print("initial site 40", int(high), *replay(high))
        return
    for slot, i in enumerate(LABELS):
        print("state", slot, "label", i, "oscillator", PHASES[i] >> 11 & 1,
              "sites 11,20", PHASES[i] >> 11 & 1, PHASES[i] >> 20 & 1)


if __name__ == "__main__":
    main()
