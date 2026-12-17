"""A variable-length cyclic-tag tape with a recurring generated append decision."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview import tag_relay_apex_lane as lane
from research.tag_relay_apex.pin import tag_relay_apex_pin as pin


APPEND = ("01", "0110", "10", "")
WORDS = (
    {"0": 0, "10110": 3, "": 5, "1": 7, "110": 9, "001": 11, "00110": 14, "010": 15},
    {"01": 0, "10": 3, "": 5, "1001": 8, "0101": 11, "0110": 14, "011001": 15},
    {"0": 0, "1": 2, "": 5, "110": 8, "11001": 9, "0010110": 11, "101": 12,
     "001": 14, "00110": 15},
    {"01": 0, "10": 3, "": 5, "1001": 8, "100110": 9, "010110": 11, "1010": 12,
     "0110": 15},
)
LAND = (
    (15, 5, 8, 5, 8, 5, 5, 14, 11, 14, 0, 3, 0, 0, 5, 3),
    (15, 5, 5, 14, 5, 2, 5, 0, 5, 8, 11, 5, 5, 12, 5, 9),
    (3, 5, 9, 3, 5, 5, 15, 5, 5, 0, 12, 8, 5, 11, 5, 15),
    (0, 5, 14, 11, 9, 7, 15, 0, 3, 15, 11, 14, 7, 3, 5, 9),
)
COMMANDS = tuple(tuple(tuple(land[pin.ARRIVE[u][i]] for u in range(2))
                       for i in pin.ENCODE) for land in LAND)
TAPS = (0, 1, 5, 16, 20)
LENGTH = ((3227, 3381, 3225), (3018, 3341, 3302), (3022, 3343, 3381), (3014, 3200, 3083))
DATA = ((3100, 2922, 3163, 2924, 2735, 2737, 2741),
        (3100, 2974, 2948, 2932, 2735, 2922, 2737),
        (3100, 3012, 3088, 3025, 2983, 3162, 2735),
        (3100, 2967, 2948, 2932, 2983, 2735, 2737))


def taps(s):
    return "".join(s[i] for i in TAPS)


CODES = {taps(word(p, 21)): i for i, p in enumerate(PHASES)}


def pop(w, n, bit):
    return w[1:]+APPEND[n % 4] if w and bit == "1" else w[1:]


def observe(c, i, *, right="0", backend="auto"):
    """Read ten raw cells on the common launch prefix of any visit."""
    if c not in range(4) or i not in WORDS[c].values():
        raise ValueError("invalid cursor and phase")
    row = lane.board(i, right=right, backend=backend)
    windows = [(702, j-3669, 1) for j in LENGTH[c]] + [(795, j-3576, 1) for j in DATA[c]]
    _, raw = sample(row, windows, backend)
    size = int("".join(raw[2::-1]), 2)
    return size, "".join(raw[3:])


def board(w, visits, *, future="", backend="auto"):
    """Western commands depend only on the horizon and the continuation."""
    if w not in WORDS[0] or visits < 1:
        raise ValueError("invalid initial word or horizon")
    tables = tuple(COMMANDS[j % 4] for j in range(visits))
    y = pin.supply(tables, future, backend)
    i = WORDS[0][w]
    return Row(y+word(PHASES[i], WIDTHS[i]), -len(y))


@dataclass(frozen=True)
class Report:
    backend: str
    ticks: int
    tape: tuple
    sent: str
    delivered: str


def replay(w, visits, *, flips=(), future="", backend="auto"):
    """Replay a single cone. Flips follow the reads and change only x=42512."""
    changes = set(flips)
    if any(j not in range(visits) for j in changes):
        raise ValueError("flip outside horizon")
    x = board(w, visits, future=future, backend=backend)
    windows = [(0, 0, max(WIDTHS))]
    edits = []
    for j in range(visits):
        date = j*pin.PERIOD+pin.AT
        if j in changes:
            edits.append((date, pin.SITE))
        windows.extend([(date, pin.SITE, 38), ((j+1)*pin.PERIOD, 0, max(WIDTHS))])
    if future:
        windows.insert(-1, (visits*pin.PERIOD, -len(future), len(future)))
    engine, raw = sample(x, windows, backend, flips=edits)
    if future and raw.pop(-2) != future:
        raise AssertionError("lost the western continuation")
    observed, sent, delivered = [], "", ""
    for j, bits in enumerate(raw[::2]):
        i = CODES[taps(bits)]
        if i != WORDS[j % 4][w] or not bits.startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("wrong phase", j, i, w))
        observed.append(w)
        if j == visits:
            break
        packet = raw[2*j+1]
        if packet != word(pin.MESSAGES[i], 38) or packet[0] != (w or "1")[0]:
            raise AssertionError(("wrong message", j, packet))
        sent += packet[0]
        bit = str(int(packet[0]) ^ (j in changes))
        if j % 4 in (1, 2) and bit > packet[0]:
            raise ValueError("only erasures are supported on cursors one and two")
        delivered += bit
        w = pop(w, j, bit)
    return Report(engine, visits*pin.PERIOD, tuple(observed), sent, delivered)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", nargs="?", choices=tuple(WORDS[0]), default="010")
    cli.add_argument("--visits", type=int, default=6)
    cli.add_argument("--flip", type=int, nargs="*", default=[])
    args = cli.parse_args()
    print(replay(args.word, args.visits, flips=args.flip, future="1101001"))
