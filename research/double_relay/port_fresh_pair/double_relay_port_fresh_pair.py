"""Counterfactual two-digit writes on one fixed Fresh cyclic tag installation."""
from argparse import ArgumentParser

from research.double_relay.port.double_relay_port import PACKET, PERIOD, WRITE, Trace
from research.double_relay.port_admission.double_relay_port_admission import LABELS, _pack, _pair, pulses, rotate
from research.double_relay.port_fresh.double_relay_port_fresh import cycle, install, pins, source, start
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import LABEL
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import binary
from research.two_feedback.five.two_feedback_five import PACKETS


def _targets(initial, goals):
    r = len(binary(initial))
    goals = tuple(tuple(round_) for round_ in goals)
    if not goals:
        raise ValueError("supply at least one round")
    for round_ in goals:
        if len(round_) != r+1:
            raise ValueError("one target after the writes and one after each older bit")
        for desired in round_:
            _pair(desired)
    return goals


def changes(initial, pair, goals):
    """Only x = −301 changes, exactly four ticks before a measured packet."""
    _pair(pair)
    p = 4*len(binary(initial))+16
    edits = []
    for k, round_ in enumerate(_targets(initial, goals)):
        for j, desired in enumerate(round_):
            # At crossing j the second digit is exposed first.
            slots = (2, 5) if not j else (4*j+6, 4*j+5)
            for i, (x, y) in enumerate(zip(pair, desired)):
                if x != y:
                    edits.append((PERIOD*(p*k+slots[i])+WRITE-4, -301))
            pair = desired
        pair = rotate(pair)
    return tuple(sorted(edits))


def _measure(board, edits, backend):
    station = tuple(board.labels(flips=edits, backend=backend))
    windows = [(PERIOD*i+t, j, w) for i in range(board.count)
               for t, j, w in ((533, -248, 8), (WRITE, -308, 8), (PERIOD, 7, 1))]
    data = tuple(map(packed, sample(board.row, windows, backend, flips=edits)[1]))
    events = tuple(board.events(through=board.end, flips=edits))
    return Trace(station, data[::3], data[1::3], data[2::3], events)


def _check(trace, initial, later, pair, goals, edits):
    """Check measured transitions, all raw pins and the ordinary CTS payloads."""
    p = 4*len(initial)+16
    if trace.station[0] != _pack(pair):
        raise AssertionError("wrong initial pair")
    opcodes = cycle(initial)+cycle(later)*(len(goals)-1)
    edited = {(t-WRITE+4)//PERIOD for t, _ in edits}
    for n, (q, previous) in enumerate(zip(trace.station[1:], trace.station)):
        expected = previous if n == 0 else opcodes[n-1][previous]
        if n in edited:
            expected = (0, 2, 1, 4, 3)[expected]
        if q != expected or trace.entered[n] != PACKETS[LABEL[previous]]:
            raise AssertionError("unexpected transition")
        if trace.written[n] != PACKET[q]:
            raise AssertionError("wrong written packet")
        if q in (1, 2) and trace.pin[n] != q-1:
            raise AssertionError("unfaithful station pin")
    if trace.events != tuple((PERIOD*n+1118, q) for n, q in enumerate(trace.station[1:])):
        raise AssertionError("wrong all-time detector stream")
    hits = []
    for k, round_ in enumerate(goals):
        d = later if k else initial
        a = k*p
        raw = tuple(map(pins, trace.written[a:a+p]))
        x, y = map(int, round_[0])
        if raw[2] != (x, int(pair[1])) or raw[5] != (y, x):
            raise AssertionError("a write changed the companion")
        for j, digit in enumerate(d):
            i = 4*j+6
            u, v = map(int, round_[j+1])
            if raw[i:i+5] != ((x, y), (x ^ int(digit), y), (x, y), (v, x), (u, v)):
                raise AssertionError("a crossing changed the older digit or a stored value")
            x, y = u, v
        if raw[p-10:p-7] != ((x, y), (x, y), (y, x)):
            raise AssertionError("FIFO return failed")
        # Read the source beginning with the final chosen pair for this round.
        words = [w for _, w in source(later).states(start(d, round_[-1]), len(d)+13)]
        for i, word in enumerate(words[-6:]):
            if word[0] == "1":
                hits.append(PERIOD*(a+p-6+i)+1118)
        pair = rotate(round_[-1])
    if pulses(trace) != tuple(hits):
        raise AssertionError("wrong payload highs")


def replay(initial, later, pair, goals, *, backend="auto"):
    goals = _targets(initial, goals)
    board = install(initial, later, (4*len(initial)+16)*len(goals), pair, backend=backend)
    edits = changes(initial, pair, goals)
    trace = _measure(board, edits, backend)
    _check(trace, initial, later, pair, goals, edits)
    return trace


def trial(initial, later, pair, target, rounds=1, *, backend="auto"):
    """At most two changes in round zero, then ordinary evolution."""
    _natural(rounds)
    _pair(target)
    goals = []
    for _ in range(rounds):
        goals.append((target,)*(1+len(initial)))
        target = rotate(target)
    return replay(initial, later, pair, goals, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", nargs="?", default="1")
    parser.add_argument("--later")
    parser.add_argument("--pair", choices=LABELS[1:], default="11")
    parser.add_argument("--targets", default="00", help="one pair or comma-separated crossing targets")
    args = parser.parse_args()
    m = args.later if args.later is not None else "0"*len(args.initial)
    values = args.targets.split(",")
    if len(values) == 1:
        values *= len(args.initial)+1
    observed = replay(args.initial, m, args.pair, [values])
    print("Physical edits", changes(args.initial, args.pair, [values]))
    print("Station labels", observed.station)
    print("Payload highs", pulses(observed))
