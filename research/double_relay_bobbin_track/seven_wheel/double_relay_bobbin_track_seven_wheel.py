"""A seven-phase alarm on the single-column Diagonal register.

The raw pair demo reads two turns of one unedited orbit from state zero.
No Queue sender is assumed in that demo.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import (
    ARRIVAL, BYPASS, LABELS, MARK, OPEN, PERIOD, PORT, SLOT, issue, offset, tag,
)
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import LENGTH, PROBES, SITE, pattern
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, board, compile as bridge
from research.track_chime.beat.track_chime_beat import _wait

ROUND = SLOT*7
HOP = 64360 + 187560*391
TRIPLE = (5, 5, 5)
PAIR = (0, 4)
INVERSE = (7, 13, 2, 1, 0, 10, 14, 4, 8, 6, 11, 5, 12, 3, 9, 15)


def advance(code, phase, state, bit):
    if state == 3 or not bit:
        return state
    if code == TRIPLE:
        return state+1 if phase == 5 else 0
    first, last = code
    if state == 1 and phase == last:
        return 3
    return int(phase == first)


def table(code, phase):
    result = [INVERSE[LABELS[3]]]*16
    for state, i in enumerate(LABELS[:3]):
        for bit, j in enumerate(OPEN[i]):
            out = advance(code, phase, state, bit)
            result[j] = INVERSE[LABELS[out]]
    return tuple(result)


def _prefix(mapping, future, backend):
    lower = future
    for _ in range(4):
        lower = _wait(1240, lower, backend)
    lower = board(bridge(mapping), 0, lower, backend=backend).data[:-WIDTHS[0]]
    west = issue(lower, backend)
    if len(west) != SLOT + len(future):
        raise AssertionError("western control width")
    return west


@lru_cache(maxsize=2)
def west(code, n, turns, backend):
    # Only the detector cone of the next turn is needed.
    future = board(bridge(table(code, (n+turns)*SLOT % 7)), 0, backend=backend)
    lower = issue(future.data[:-WIDTHS[0]][-(2109+LENGTH-SITE):], backend)
    for m in reversed(range(n, n+turns)):
        lower = _prefix(table(code, m*SLOT % 7), lower, backend)
    return lower


def replay(high=True, *, code=PAIR, n=0, state=0, turns=2, tail="", backend="auto"):
    """Use one seed for the whole run, including the next alarm probes."""
    if turns <= 0 or n < 0 or state not in range(4):
        raise ValueError("invalid initial checkpoint, turn number or duration")
    lower = west(code, n, turns, backend)
    i = LABELS[state]
    row = Row(lower + word(PHASES[i], WIDTHS[i]) + tag(i, high) + tail, -len(lower))
    probes = tuple(range(7)) + PROBES
    points = []
    for m in range(turns+1):
        t = m*SLOT
        points += [(t, 0, max(WIDTHS))]
        points += [(t+ARRIVAL+offset(j), PORT+offset(j), 1) for j in OPEN]
        points += [(t+PERIOD, 0, max(WIDTHS)), (t+PERIOD+7, 17, 1), (t+PERIOD+8, 17, 1)]
        points += [(t+MARK+j, SITE, 1) for j in probes]
        if m < turns:
            points.append((t+PERIOD+FULL_COST, 0, max(WIDTHS)))
    engine, values = sample(row, points, backend)
    raw = iter(values)
    trace = []
    for m in range(turns+1):
        phase = (n+m)*SLOT % 7
        label = LABELS[state]
        if not next(raw).startswith(word(PHASES[label], WIDTHS[label])):
            raise AssertionError(("checkpoint", m, state))
        contacts = "".join(next(raw) for _ in OPEN)
        packet, data, enable = next(raw), next(raw), next(raw)
        if state < 3 and (contacts[state] != data or (m == 0 and int(data) != high)):
            raise AssertionError(("request", m, contacts, data))
        if int(enable) != (state < 3) or (state == 3 and data != "0"):
            raise AssertionError(("enable", m, data, enable))
        j = OPEN[label][int(data)] if label in OPEN else BYPASS[label]
        if not packet.startswith(word(PHASES[j], WIDTHS[j])):
            raise AssertionError(("gate", m, label, j))
        bits = [next(raw) for _ in probes]
        alarm = all(b == pattern()[k] for b, k in zip(bits, probes))
        if alarm != (state == 3):
            raise AssertionError(("alarm", m, state, alarm))
        trace.append((phase, state, data+enable, alarm))
        if m < turns:
            end = table(code, phase)[j]
            if not next(raw).startswith(word(PHASES[end], WIDTHS[end])):
                raise AssertionError(("bridge", m, end))
            state = advance(code, phase, state, int(data))
    return engine, trace


def transmit(t, *, literal=False, distance=0, shared=False):
    """Proposed arrival date. No claim this sender exists on the receiver row."""
    if distance < 0 or t < 0 or t % SLOT != int(literal):
        raise ValueError("invalid station distance or source time")
    if shared:
        base = 6*t+6291450 if literal else 5*t+4194304
    else:
        base = t+(2097151 if literal else 0)
    return base + distance*HOP


def listen(dates, code=PAIR):
    """Sparse high-event trace. Bypassed lows preserve all checkpoints."""
    previous, state = -1, 0
    for i, t in enumerate(dates):
        if t <= previous or t % SLOT:
            raise ValueError("need increasing nonnegative dates on whole turns")
        previous = t
        state = advance(code, t % 7, state, True)
        yield i, t % 7, state


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--raw", action="store_true")
    parser.add_argument("--commands", type=int, default=1600)
    parser.add_argument("--word", default="00000000000")
    parser.add_argument("--literal", action="store_true")
    parser.add_argument("--shared", action="store_true")
    args = parser.parse_args()
    if args.raw:
        for high in (True, False):
            engine, trace = replay(high)
            print(engine, "initial site 40", int(high))
            for i, (phase, state, pair, marked) in enumerate(trace):
                print("turn", i, "phase", phase, "checkpoint", state, "site 17", pair,
                      "alarm", i*SLOT+MARK, marked)
        return
    from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import highs

    code = PAIR if args.shared else (4, 0) if args.literal else (1, 6)
    times = highs("001", args.word, args.commands, literal=args.literal)
    dates = (transmit(t, literal=args.literal, shared=args.shared) for t in times)
    for i, phase, state in listen(dates, code):
        print("high", i, "phase", phase, "checkpoint", state)
        if state == 3:
            break


if __name__ == "__main__":
    main()
