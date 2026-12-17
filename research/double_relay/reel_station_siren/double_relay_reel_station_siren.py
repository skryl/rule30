"""A stationary Rule 30 flag, single-cell losses and autonomous retransmission."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay.reel_feed.double_relay_reel_feed import code
from research.double_relay.reel_station.double_relay_reel_station import ANCHOR, PERIOD, SENSOR, START, seed
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.general.orbits.orbits import sample

FLAG = "0110"
SEND = {"111": FLAG, "011": "0000", "101": "1000"}
ARRIVAL = {FLAG: "0110", "0000": "1000", "1000": "0100"}
RECEIVER = {"0110": "011", "1000": "101", "0100": "111"}


@dataclass(frozen=True)
class Pass:
    tick: int
    station: str
    sent: str
    fault: bool
    received: str
    returned: str


@dataclass(frozen=True)
class Trace:
    backend: str
    passes: tuple
    flips: tuple
    column: str
    hits: tuple


def faults(rounds, lost):
    """Addresses of physical edits, with zero-based transmission indices."""
    if rounds < 1:
        raise ValueError("expected at least one round")
    pending = set(lost)
    edits, visit, ordinal = [], 0, 0
    while visit < rounds:
        erased = ordinal in pending
        if erased:
            edits.append((PERIOD*visit+102, -43))
            pending.remove(ordinal)
        visit += 2 if erased else 3
        ordinal += 1
    if pending:
        raise ValueError("loss outside the sampled transmissions")
    return tuple(edits)


def replay(rounds=6, lost=(), *, right="0", backend="auto"):
    """Read a single uninterrupted cone, even when multiple faults are tested.

    The seed is independent of the set of damaged transmissions. All bits
    sampled on the tick of a fault are read before the one-cell intervention.
    """
    changes = faults(rounds, lost)
    row = seed("111", "1"*(rounds+1), right, backend)
    windows = [(t, SENSOR, 1) for t in range(PERIOD*rounds)]
    for j in range(rounds):
        t = PERIOD*j
        windows.extend(((t, 0, 8), (t+12, 1, 1), (t+75, -32, 4), (t+102, -45, 4),
                        (t+103, -43, 1), (t+ANCHOR, START, len(SPATIAL)),
                        (t+12205, 20, 4), (t+PERIOD, 0, 8)))
        if (t+102, -43) in changes:
            windows.extend(((t+114, -54, 11), (t+270, -126, 23), (t+12205, 14, 10)))
    windows.sort()
    name, data = sample(row, windows, backend, flips=changes)
    column = "".join(z for (_, j, _), z in zip(windows, data) if j == SENSOR)
    points = {(t, j): z for (t, j, _), z in zip(windows, data) if j != SENSOR}
    history, station, lamps = [], "111", []
    for j in range(rounds):
        t = PERIOD*j
        damaged = (t+102, -43) in changes
        sent = points[t+102, -45][::-1]
        received = points[t+12205, 20]
        if points[t, 0] != word(code(station), 8) or sent != SEND[station]:
            raise AssertionError(("transmission", j, station, sent))
        if (points[t+12, 1] == "1") != (sent == FLAG):
            raise AssertionError(("contact", j))
        if sent == FLAG and points[t+75, -32] != FLAG:
            raise AssertionError(("early flag", j))
        if damaged:
            if sent != FLAG or points[t+114, -54] != word(352, 11):
                raise AssertionError(("fault", j))
            if points[t+270, -126] != word(28976, 23) or points[t+12205, 14] != packet(1):
                raise AssertionError(("flight", j))
        after = "0010" if damaged else sent
        bit = int(after[2]) ^ (int(after[1]) | int(after[0]))
        if points[t+103, -43] != str(bit):
            raise AssertionError(("successor of edited site", j))
        if received != ("1000" if damaged else ARRIVAL[sent]):
            raise AssertionError(("receipt", j, received))
        returned = RECEIVER[received]
        if points[t+PERIOD, 0] != word(code(returned), 8):
            raise AssertionError(("feedback", j))
        if points[t+ANCHOR, START] == SPATIAL:
            lamps.append(t+ANCHOR)
        history.append(Pass(t, station, sent, damaged, received, returned))
        station = returned
    hits = tuple(starts(column))
    if hits != tuple(lamps) or hits != tuple(v.tick+ANCHOR for v in history if v.received == FLAG):
        raise AssertionError(("detector", hits, lamps))
    return Trace(name, tuple(history), changes, column, hits)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("rounds", type=int)
    cli.add_argument("--lost", nargs="*", type=int, default=(), help="zero-based transmissions")
    args = cli.parse_args()
    trace = replay(args.rounds, args.lost)
    for v in trace.passes:
        suffix = "   one cell cleared" if v.fault else ""
        print(f"{v.tick:7d}   {v.station}   {v.sent} → {v.received}   {v.returned}{suffix}")
    print(f"{trace.backend}, {len(trace.column)} consecutive samples, alarm starts {trace.hits}")
