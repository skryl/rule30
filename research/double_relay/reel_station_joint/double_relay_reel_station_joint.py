"""Two live child flags on every positive Refrain pass, with joint readout."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.siren.compass_siren import FLAG
from research.double_relay.reel_feed.double_relay_reel_feed import code
from research.double_relay.reel_station.double_relay_reel_station import ANCHOR, PERIOD, SENSOR, START, seed
from research.double_relay.reel_station_refrain.double_relay_reel_station_refrain import WINDOWS, source
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.general.orbits.orbits import sample

STRIP = 1812516487175
SITES = (-72, -69)
PAYLOAD = {"00": FLAG, "01": "0001", "10": "0100", "11": FLAG}
PACKETS = {"00": 7319064, "01": 6092736, "10": 7002584, "11": 5948952}


def date(k):
    """Tick of the two probes. k=0 is the first enabled transmission."""
    return PERIOD*(k+1)+154


def changes(pair, k):
    if pair not in PAYLOAD or k < 0:
        raise ValueError("expected a pair of bits and a nonnegative index")
    return tuple((date(k), site) for site, bit in zip(SITES, pair) if bit == "0")


@dataclass(frozen=True)
class Trace:
    backend: str
    words: tuple
    children: tuple
    packet: str
    arrivals: tuple
    registers: tuple
    column: str
    starts: tuple


def replay(pair="11", k=0, *, following=2, right="0", backend="auto"):
    """Keep high probes intact, clear low probes on one chosen visit.

    Sample the whole column and the original words before any intervention.
    The pair does not enter the row constructor.
    """
    flips = changes(pair, k)
    if following < 0:
        raise ValueError("expected a nonnegative number of following visits")
    rounds = k+2+following
    row = seed("101", "1"+"0"*rounds, right, backend)
    windows = list(WINDOWS)
    windows.extend((t, SENSOR, 1) for t in range(PERIOD*rounds))
    windows.extend(((date(k), -90, 41), (date(k)+12, -78, 25)))
    for j in range(rounds):
        t = PERIOD*j
        windows.extend(((t+154, -74, 8), (t+ANCHOR, START, len(SPATIAL)),
                        (t+12205, 20, 4), (t+PERIOD, 0, 8)))
    windows.sort()
    name, data = sample(row, windows, backend, flips=flips)
    points = dict(zip(windows, data))
    words = tuple(points[p] for p in WINDOWS)
    if words != source():
        raise AssertionError(("Siren source", words))
    if points[date(k), -90, 41] != word(STRIP, 41):
        raise AssertionError("missing common pair neighborhood")
    packet = points[date(k)+12, -78, 25]
    if packet != word(PACKETS[pair], 25):
        raise AssertionError(("wrong joint result", packet))
    children = tuple(points[date(j), -74, 8] for j in range(rounds-1))
    for j, s in enumerate(children):
        if (j <= k or pair != "10") and s != words[-1]:
            raise AssertionError(("missing raw pair", j, s))
    arrivals = tuple(points[PERIOD*j+12205, 20, 4] for j in range(rounds))
    later = "1000" if pair == "10" else FLAG
    expected = ("0100",)+(FLAG,)*k+(PAYLOAD[pair],)+(later,)*following
    if arrivals != expected:
        raise AssertionError(("wrong receiver word", arrivals, expected))
    registers = tuple(points[PERIOD*(j+1), 0, 8] for j in range(rounds))
    result = ("111",)+("010",)*k
    result += ("110",)+("100",)*following if pair == "10" else ("010",)*(1+following)
    if registers != tuple(word(code(d), 8) for d in result):
        raise AssertionError(("wrong returned digits", registers, result))
    column = "".join(s for (_, j, _), s in zip(windows, data) if j == SENSOR)
    hits = tuple(starts(column))
    lamps = tuple(t for (t, j, _), s in points.items() if j == START and s == SPATIAL)
    expected = tuple(PERIOD*j+ANCHOR for j, s in enumerate(arrivals) if s == FLAG)
    if hits != lamps or hits != expected:
        raise AssertionError(("unexpected alarm", hits, lamps, expected))
    return Trace(name, words, children, packet, arrivals, registers, column, hits)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("pair", choices=tuple(PAYLOAD), nargs="?", default="11")
    cli.add_argument("-k", type=int, default=0, help="zero-based positive pass")
    cli.add_argument("--following", type=int, default=2)
    args = cli.parse_args()
    report = replay(args.pair, args.k, following=args.following)
    print("Source snapshots", *report.words)
    print("Raw windows before probes", *report.children)
    print("Erased cells", changes(args.pair, args.k))
    print("Receiver", *report.arrivals)
    print("Returned rows", *report.registers)
    print(f"{report.backend}, {len(report.column)} samples, starts {report.starts}")
