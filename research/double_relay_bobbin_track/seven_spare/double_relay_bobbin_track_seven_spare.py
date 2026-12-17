"""Five logical states in the physical seven-phase Diagonal register.

The western table maps the current choice into the next phase's labels.
Bypass 8 is quiet, while bypass 4 emits the fixed all-tick detector word.
The external delivery test and the raw orbit demo are separate.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay_bobbin_track.seven_wheel.double_relay_bobbin_track_seven_wheel import (
    ARRIVAL, BYPASS, INVERSE, MARK, OPEN, PAIR, PERIOD, PORT, SLOT,
    _prefix, issue, offset, tag, transmit,
)
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import LENGTH, PROBES, SITE, pattern
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, board, compile as bridge


def validate(code):
    if len(code) != 2 or code[0] == code[1] or not all(0 <= v < 7 for v in code):
        raise ValueError("need two distinct phases modulo seven")


def encode(code, phase, state):
    if phase == code[0]:
        return (5, 8, 6, 9, 4)[state]
    return (8, 5, 6, 9, 4)[state]


def advance(code, phase, state, bit):
    if state == 4 or not bit:
        return state
    if phase == code[0]:
        return state | 1
    if phase == code[1] and state % 2:
        return state+1
    return state & ~1


def table(code, phase):
    validate(code)
    result = [INVERSE[4]]*16
    for state in range(5):
        i = encode(code, phase, state)
        branches = OPEN[i] if i in OPEN else (BYPASS[i],)*2
        for bit, j in enumerate(branches):
            out = advance(code, phase, state, bit)
            result[j] = INVERSE[encode(code, (phase+SLOT) % 7, out)]
    return tuple(result)


@lru_cache(maxsize=3)
def west(code, n, turns, backend):
    future = board(bridge(table(code, (n+turns)*SLOT % 7)), 0, backend=backend)
    lower = issue(future.data[:-WIDTHS[0]][-(2109+LENGTH-SITE):], backend)
    for m in reversed(range(n, n+turns)):
        lower = _prefix(table(code, m*SLOT % 7), lower, backend)
    return lower


def replay(high=True, *, code=PAIR, n=0, state=2, turns=2, tail="", backend="auto"):
    """Replay an unedited orbit and check every state, gate and alarm."""
    if turns <= 0 or n < 0 or state not in range(5):
        raise ValueError("invalid checkpoint, turn or duration")
    lower = west(code, n, turns, backend)
    i = encode(code, n*SLOT % 7, state)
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
        i = encode(code, phase, state)
        if not next(raw).startswith(word(PHASES[i], WIDTHS[i])):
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


def listen(dates, code=PAIR):
    """Skip all-low turns. Each such turn preserves the logical state."""
    validate(code)
    state, previous = 0, -1
    for i, t in enumerate(dates):
        if t <= previous or t % SLOT:
            raise ValueError("need strictly increasing whole turns")
        previous = t
        state = advance(code, t % 7, state, True)
        yield i, t % 7, state


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--literal", action="store_true")
    ap.add_argument("--raw", action="store_true")
    ap.add_argument("--lost", type=int, default=1)
    args = ap.parse_args()
    if args.raw:
        for high in (True, False):
            print("initial site 40", int(high), *replay(high))
        return
    from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import highs

    for w in ("0", "00000000001"):
        dates = highs("001", w, 1000, literal=args.literal)
        stream = (transmit(t, literal=args.literal, shared=True)
                  for i, t in enumerate(dates) if i != args.lost)
        result = tuple(listen(stream))
        print(w, "omission", args.lost, "states", "".join(str(s) for _, _, s in result),
              "latched", result[-1][-1] == 4)


if __name__ == "__main__":
    main()
