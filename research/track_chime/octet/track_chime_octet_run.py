"""One live Octet slot and every probe of its next alarm, without edits."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import LENGTH, PROBES, SITE, pattern
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, board, compile as bridge
from research.tag_relay_apex.overview.tag_relay_apex_return import turn
from research.track_chime.beat.track_chime_beat import SLOT, _wait
from research.track_chime.trio.track_chime_trio import advance, parameters
from research.track_chime.octet import track_chime_octet as gate

WAITS = (442,)*9
START = gate.PERIOD+2109


def idle(m):
    return bool((m//2) % 2)


def encode(r, d, state):
    if d:
        return (12, 10, 13, 2)[state]
    return 6 if state == 3 else (5, 9, 4)[(state-r) % 3]


def recover(phase, r, label):
    if label in (10, 15, 0, 8):
        return True, (10, 15, 0, 8).index(label)
    if label == 5:
        return False, 3
    if label == gate.HIGH:
        return False, advance(r, phase)
    return False, (r+{11: 1, 14: 2}.get(label, 0)) % 3


def pad(i):
    for k in WAITS:
        i = turn(k, i)
    return i


def outcome(i, b):
    if i == gate.OPEN:
        return gate.HIGH if b else gate.LOW
    return gate.BYPASS[i]


@lru_cache(maxsize=140)
def table(m):
    phase, r, q = parameters(m)
    permutation = tuple(map(pad, range(16)))
    result = []
    for i in range(16):
        d, s = recover(phase, r, i)
        result.append(permutation.index(encode(q, d ^ bool(m % 2), s)))
    return tuple(result)


@lru_cache(maxsize=1)
def prepare(m, backend):
    suffix = board(bridge(table(m+1)), 0, backend=backend)
    tape = gate.issue(suffix.data[:-WIDTHS[0]][-(2109+LENGTH-SITE):], backend)
    future = tape[-(START+LENGTH-SITE):]
    y = future
    for k in reversed(WAITS):
        y = _wait(k, y, backend)
    lower = board(bridge(table(m)), 0, y, backend=backend).data[:-WIDTHS[0]]
    result = gate.issue(lower, backend)
    if len(result) != SLOT+len(future):
        raise AssertionError("slot geometry")
    return result, future


def replay(m=136, state=2, east="", *, backend="auto"):
    """Start with a specified register stage. The following alarm is a raw measurement."""
    if m < 0 or state not in range(4):
        raise ValueError("expected a nonnegative subslot and a stage in 0..3")
    phase, r, q = parameters(m)
    i = encode(r, idle(m), state)
    west, future = prepare(m, backend)
    row = Row(west+word(PHASES[i], WIDTHS[i])+east, -len(west))
    probes = tuple(range(7))+PROBES
    points = [(gate.ARRIVAL, gate.PORT, 5), (gate.PERIOD, 0, max(WIDTHS))]
    points += [(START+j, SITE, 1) for j in probes]
    points += [(gate.PERIOD+FULL_COST, 0, max(WIDTHS)), (SLOT, -len(future), len(future)+max(WIDTHS))]
    points += [(SLOT+START+j, SITE, 1) for j in probes]
    engine, data = sample(row, points, backend)
    contact, returned = data[:2]
    asked = not idle(m) and state == r
    if (contact[0] == "0") != asked:
        raise AssertionError(("request", m, state, contact))
    pulse = gate.logic(contact[2:])
    label = outcome(i, pulse)
    if not returned.startswith(word(PHASES[label], WIDTHS[label])):
        raise AssertionError(("gate", i, contact, label))
    first = all(b == pattern()[j] for b, j in zip(data[2:], probes))
    landed, final = data[2+len(probes):4+len(probes)]
    code = table(m)[label]
    if not landed.startswith(word(PHASES[code], WIDTHS[code])):
        raise AssertionError(("bridge", code))
    new = advance(state, phase) if asked and pulse else state
    j = encode(q, idle(m+1), new)
    if not final.startswith(future+word(PHASES[j], WIDTHS[j])):
        raise AssertionError(("return", j))
    second = all(b == pattern()[j] for b, j in zip(data[-len(probes):], probes))
    if (first, second) != (state == 3 and not idle(m), new == 3 and not idle(m+1)):
        raise AssertionError(("alarm", first, second))
    return engine, contact, new, first, second


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--slot", type=int, default=136)
    cli.add_argument("--state", type=int, choices=range(4), default=2)
    cli.add_argument("--east", default="")
    args = cli.parse_args()
    print("backend, contact, new stage and two measured alarms",
          replay(args.slot, args.state, args.east))
