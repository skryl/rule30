"""Three self-terminating tapes repeatedly rewrite a fixed Rule 30 port."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay.reel_feed.double_relay_reel_feed import code
from research.double_relay.reel_station.double_relay_reel_station import ANCHOR, PERIOD, SENSOR, START, seed
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program

PRIMARY = Program(("001",))
OTHER = Program(("10", "1", ""))
INITIAL = {"1": "111", "01": "101", "001": "011"}
CANONICAL = {"1": "110", "01": "011", "001": "001"}
SHORT = {("1", "01"): "010", ("01", "1"): "111", ("001", "1"): "101"}
RECEIVE = {"1": "0110", "01": "0100", "001": "1000"}


def decode(bits):
    """The tape is the prefix through the first one."""
    if len(bits) != 3 or set(bits)-{"0", "1"} or "1" not in bits:
        raise ValueError("expected three bits with a stop one")
    return bits[:bits.index("1")+1]


def other(bits):
    """Optional reading of a canonical three-site packet."""
    if bits not in CANONICAL.values():
        raise ValueError("the alternate reading requires a canonical packet")
    a, b, c = bits
    return (0, c) if b == "0" else (1+int(a), c+a)


def changes(bits, target, short):
    old = decode(bits)
    if target not in CANONICAL or CANONICAL[old] != bits:
        raise ValueError("expected a canonical old packet and a legal target")
    new = SHORT.get((old, target), CANONICAL[target]) if short else CANONICAL[target]
    return tuple(-69+j for j, (a, b) in enumerate(zip(bits, new)) if a != b)


def clock(k):
    return PERIOD*k+154


@dataclass(frozen=True)
class Trace:
    backend: str
    before: tuple
    packets: tuple
    words: tuple
    arrivals: tuple
    column: str
    starts: tuple
    flips: tuple


def replay(initial="1", rounds=5, *, edit=None, short=False, right="0", backend="auto"):
    """Run one fixed high command stream. A diagnostic edit is (pass, tape).

    The unedited path consults no source transition before sampling. The
    diagnostic path first measures the packet on an unedited cone. Its
    comparison uses the same initial row.
    """
    if initial not in INITIAL or rounds < 1:
        raise ValueError("expected 1, 01 or 001 and a positive visit count")
    if edit is not None:
        k, target = edit
        if k not in range(rounds) or target not in CANONICAL:
            raise ValueError("expected an in-range pass and a legal tape")
    row = seed(INITIAL[initial], "1"*(rounds+1), right, backend)
    flips = ()
    if edit is not None:
        raw = sample(row, [(clock(k), -69, 3)], backend)[1][0]
        flips = tuple((clock(k), x) for x in changes(raw, target, short))
    windows = [(t, SENSOR, 1) for t in range(PERIOD*rounds)]
    for j in range(rounds):
        t = PERIOD*j
        windows.extend(((t+154, -74, 8), (t+ANCHOR, START, len(SPATIAL)),
                        (t+12205, 20, 4), (t+PERIOD, 0, 8)))
    windows.sort()
    name, samples = sample(row, windows, backend, flips=flips)
    points = dict(zip(windows, samples))
    column = "".join(s for (_, x, _), s in zip(windows, samples) if x == SENSOR)
    hits = tuple(starts(column))
    lamps = tuple(t for (t, x, _), s in points.items() if x == START and s == SPATIAL)
    before = tuple(points[clock(j), -74, 8] for j in range(rounds))
    packets = list(s[5:] for s in before)
    if edit is not None:
        for _, x in flips:
            i = x+69
            p = packets[k]
            packets[k] = p[:i]+str(1-int(p[i]))+p[i+1:]
    words = tuple(decode(p) for p in packets)
    arrivals = tuple(points[PERIOD*j+12205, 20, 4] for j in range(rounds))

    # Both source orbits are checked only after the physical sampling.
    expected = initial
    for j, observed in enumerate(words):
        if before[j] != "01100"+CANONICAL[expected]:
            raise AssertionError(("unexpected incoming packet", j, before[j], expected))
        if edit is not None and j == k:
            expected = target
        if observed != expected or arrivals[j] != RECEIVE[expected]:
            raise AssertionError(("wrong tape or receipt", j, observed, expected, arrivals[j]))
        successor = list(PRIMARY.states(expected, 1))[1][1]
        if packets[j] == CANONICAL[expected]:
            phase, tape = other(packets[j])
            if list(OTHER.states(tape, 1, phase))[1] != other(CANONICAL[successor]):
                raise AssertionError(("alternate transition", j, tape, successor))
        if points[(j+1)*PERIOD, 0, 8] != word(code(INITIAL[successor]), 8):
            raise AssertionError(("returned register", j, successor))
        expected = successor
    wanted = tuple(j*PERIOD+ANCHOR for j, w in enumerate(words) if w[0] == "1")
    if hits != wanted or lamps != hits:
        raise AssertionError(("alarm disagreement", hits, lamps, wanted))
    return Trace(name, before, tuple(packets), words, arrivals, column, hits, flips)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("tape", choices=INITIAL, nargs="?", default="1")
    cli.add_argument("--rounds", type=int, default=5)
    cli.add_argument("--edit", nargs=2, metavar=("PASS", "TAPE"))
    cli.add_argument("--short", action="store_true")
    args = cli.parse_args()
    change = (int(args.edit[0]), args.edit[1]) if args.edit else None
    result = replay(args.tape, args.rounds, edit=change, short=args.short)
    for i, tape in enumerate(result.words):
        print(f"t={clock(i):6}  incoming {result.before[i]}  payload {result.packets[i]}"
              f"  tape {tape:3}  received {result.arrivals[i]}")
    print("Changes", result.flips)
    print(f"{result.backend}, {len(result.column)} samples, starts {result.starts}")
