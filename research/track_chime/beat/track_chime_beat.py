"""Four high pulses, a stationary five-state receiver, and a rolling alarm.

The raw demo replays one full subslot, including its sample, update, phase
restoration and detector. An emitter connecting the Queue remains open.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import LENGTH, PROBES, SITE, pattern
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, board, compile as bridge
from research.tag_relay_apex.overview.tag_relay_apex_land import supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import distance, period, turn
from research.tag_relay_apex.selvedge_wide.tag_relay_apex_selvedge_wide import stack
from research.track_chime.overview.track_chime import phase_step
from research.track_chime.gate import track_chime_gate as gate

WAITS = (1241, 1241, 1242, 1242)
SLOT = 2**20
BLOCK = 4*SLOT
START = gate.PERIOD+2109


def focus(phase, j):
    order = (1, 3, 2, 0) if phase in (6, 26) else (0, 2, 1, 3)
    return order[j % 4]


def encode(r, state):
    return 6 if state == 4 else (5, 9, 4, 12)[(state-r) % 4]


def recover(phase, r, label):
    if label == 5:
        return 4
    if label == gate.HIGH:
        return phase_step(r, phase)
    return (r+{11: 1, 13: 2, 12: 3}.get(label, 0)) % 4


def pad(label):
    for k in WAITS:
        label = turn(k, label)
    return label


@lru_cache(maxsize=140)
def table(phase, r, q):
    permutation = tuple(map(pad, range(16)))
    return tuple(permutation.index(encode(q, recover(phase, r, i))) for i in range(16))


def outcome(i, pulse):
    if i == gate.OPEN:
        return gate.HIGH if pulse else gate.LOW
    return gate.BYPASS[i]


def parameters(m):
    """The control is fixed and independent of the arriving pulses."""
    phase = (BLOCK*(m//4)) % 35
    next_phase = (BLOCK*((m+1)//4)) % 35
    return phase, focus(phase, m), focus(next_phase, m+1)


def _wait(k, future, backend):
    """Use a common certified stack of spins rather than one subprocess per spin."""
    spins, edges = stack(k, backend)
    y = preload(future, 16*k, edges, backend)+spins
    n = distance(k)
    dist, date = 1736+9*n, 1500+10*n
    y = preload(supply(y, backend), TICKS, clock(), backend)
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y+word(FACE, WIDTH)[:-2], date, rim, backend)
    data = load(west+panel(n), backend)
    if len(data) != len(future)+period(k):
        raise AssertionError("restoration geometry")
    return data


@lru_cache(maxsize=2)
def _west(mapping, future, backend):
    y = future
    for k in reversed(WAITS):
        y = _wait(k, y, backend)
    scripts = bridge(mapping)
    lower = board(scripts, 0, y, backend=backend).data[:-WIDTHS[0]]
    result = gate.issue(lower, backend)
    if len(result) != SLOT+len(future):
        raise AssertionError("subslot geometry")
    return result


def west(m, future, backend):
    return _west(table(*parameters(m)), future, backend)


@lru_cache(maxsize=1)
def following(mapping, backend):
    """Only the next alarm cone needs a western continuation."""
    row = board(bridge(mapping), 0, backend=backend)
    tape = gate.issue(row.data[:-WIDTHS[0]][-(2109+LENGTH-SITE):], backend)
    return tape[-(START+LENGTH-SITE):]


def subslot(params, state, east, backend, mapping, encoder, advance, latched, *, after=None):
    """Replay one subslot and optionally the entire next detector sample set."""
    phase, r, q = params
    i = encoder(r, state)
    future = following(after, backend) if after is not None else "101101010101"
    lower = _west(mapping, future, backend)
    row = Row(lower+word(PHASES[i], WIDTHS[i])+east, -len(lower))
    probes = tuple(range(7))+PROBES
    points = [(gate.ARRIVAL, gate.PORT, 5), (gate.PERIOD, 0, max(WIDTHS))]
    points += [(START+j, SITE, 1) for j in probes]
    points += [(gate.PERIOD+FULL_COST, 0, max(WIDTHS)), (SLOT, -len(future), len(future)+max(WIDTHS))]
    if after is not None:
        points += [(SLOT+START+j, SITE, 1) for j in probes]
    engine, data = sample(row, points, backend)
    if after is not None:
        actual = data[-len(probes):]
        subsequent = all(b == pattern()[j] for b, j in zip(actual, probes))
        data = data[:-len(probes)]
    contact, returned = data[:2]
    landed, final = data[-2:]
    if (contact[0] == "0") != (state == r):
        raise AssertionError(("request", params, state, contact))
    pulse = gate.logic(contact[2:])
    label = outcome(i, pulse)
    if not returned.startswith(word(PHASES[label], WIDTHS[label])):
        raise AssertionError(("gate", i, contact, label))
    alarm = all(b == pattern()[j] for b, j in zip(data[2:-2], probes))
    if alarm != (state == latched):
        raise AssertionError(("detector", state, alarm))
    bridge_label = mapping[label]
    if not landed.startswith(word(PHASES[bridge_label], WIDTHS[bridge_label])):
        raise AssertionError(("bridge", bridge_label))
    new_state = advance(state, phase) if state == r and pulse else state
    j = encoder(q, new_state)
    if not final.startswith(future+word(PHASES[j], WIDTHS[j])):
        raise AssertionError(("restoration", j))
    if after is not None:
        if subsequent != (new_state == latched):
            raise AssertionError(("next detector", new_state, subsequent))
        return engine, contact, new_state, alarm, subsequent
    return engine, contact, new_state, alarm


def replay(m=0, state=0, east="", *, backend="auto"):
    """No post-start changes. Only the supplied initial east varies."""
    if state not in range(5) or m < 0:
        raise ValueError("expected a nonnegative subslot and a state in 0..4")
    params = parameters(m)
    return subslot(params, state, east, backend, table(*params), encode, phase_step, 4)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--slot", type=int, default=139)
    cli.add_argument("--state", type=int, choices=range(5), default=0)
    cli.add_argument("--east", default="")
    args = cli.parse_args()
    engine, contact, state, alarm = replay(args.slot, args.state, args.east)
    print(engine, "ticks", SLOT, "phase and pins", parameters(args.slot))
    print("contact", contact, "output state", state, "alarm", alarm)
