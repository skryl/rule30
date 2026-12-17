"""Physical Rule 30 commands for Bobbin's FIFO of one positions."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.fifo import forward_loom_bobbin_fifo as fifo
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.pin import tag_relay_apex_pin as pin
from research.tag_relay_apex.spool.tag_relay_apex_spool import CODES, taps


CATALOGUE = (None,
    fifo.State(0, (0, 2, 3)),
    fifo.State(0, (0, 4)),
    fifo.State(0, (1, 1)),
    fifo.State(0, (1, 2)),
    fifo.State(0, (1, 2, 3)),
    fifo.State(0, (2, 1)),
    fifo.State(0, (2, 2)),
    fifo.State(0, (2, 2, 3)),
    fifo.State(0, (2, 3, 0)),
    fifo.State(0, (2, 3, 1)),
    fifo.State(0, (2, 3, 2)),
    fifo.State(0, (3, 0, 1)),
    fifo.State(0, (3, 1, 1)),
    fifo.State(0, (3, 1, 2)),
    fifo.State(0, (3, 2, 1)),
    fifo.State(0, (3, 2, 2)),
    fifo.State(0, (4, 0)),
    fifo.State(0, (4, 1)),
    fifo.State(0, (4, 2)),
    fifo.State(1, (0, 1)),
    fifo.State(1, (1, 1)),
    fifo.State(1, (1, 2)),
    fifo.State(1, (1, 3)),
    fifo.State(1, (2, 1)),
    fifo.State(1, (2, 2)),
    fifo.State(1, (2, 3)),
    fifo.State(1, (3, 2)),
    fifo.State(1, (3, 3)),
    fifo.State(2, (2,)),
    fifo.State(2, (3,)),
    fifo.State(3, ()),
    fifo.State(4, (3, 1, 1)),
    fifo.State(4, (3, 1, 2)),
    fifo.State(4, (3, 2, 1)),
    fifo.State(4, (3, 2, 2)),
)
CODES_BY_PHASE = (
    (6, 32, 35, 4, 30, 31, 0, 33, 3, 25, 2, 19, 34, 0, 7, 18),
    (6, 0, 4, 0, 0, 31, 0, 3, 0, 5, 0, 8, 25, 0, 7, 17),
    (10, 0, 4, 0, 0, 31, 0, 0, 3, 25, 0, 6, 1, 0, 7, 11),
    (6, 0, 0, 4, 0, 31, 0, 16, 25, 3, 9, 7, 13, 0, 15, 14),
    (6, 0, 0, 4, 0, 31, 0, 3, 0, 21, 12, 7, 25, 0, 22, 24),
    (6, 0, 0, 4, 0, 31, 0, 3, 0, 20, 25, 7, 23, 0, 22, 26),
    (6, 0, 0, 4, 0, 31, 0, 3, 0, 27, 21, 7, 25, 0, 28, 26),
    (6, 0, 4, 0, 30, 31, 0, 3, 0, 27, 0, 7, 25, 0, 29, 23),
    (6, 0, 4, 0, 30, 31, 0, 3, 0, 25, 0, 7, 29, 0, 28, 0),
)
LAND = (
    (14, 15, 12, 9, 2, 7, 0, 11, 14, 0, 2, 5, 2, 11, 5, 9),
    (14, 11, 15, 5, 5, 8, 9, 5, 15, 11, 2, 0, 2, 0, 5, 12),
    (11, 0, 8, 9, 7, 12, 10, 5, 3, 0, 3, 5, 15, 9, 5, 14),
    (11, 10, 3, 5, 5, 7, 9, 0, 11, 15, 12, 7, 3, 0, 5, 14),
    (11, 9, 12, 5, 5, 7, 10, 0, 11, 15, 3, 5, 3, 0, 5, 14),
    (11, 12, 10, 5, 5, 7, 14, 0, 11, 15, 3, 5, 3, 0, 5, 9),
    (11, 15, 14, 5, 5, 7, 12, 0, 11, 4, 2, 5, 2, 0, 5, 9),
    (11, 0, 12, 5, 5, 7, 9, 5, 11, 4, 2, 5, 2, 0, 5, 14),
    (14, 0, 9, 5, 5, 8, 4, 5, 14, 4, 3, 5, 3, 0, 5, 5),
)
COMMANDS = tuple(tuple(tuple(land[pin.ARRIVE[u][i]] for u in range(2))
                       for i in pin.ENCODE) for land in LAND)
ENABLED = {(a, b) for a in (1, 2, 4) for b in (1, 2)} | {
    (1, 2, 3), (2, 2, 3), (2, 3, 1), (2, 3, 2)}


def enabled(s):
    return s.write == 0 and s.ones in ENABLED


def step(s, n, u=None):
    """Diagnostically replace the selected residue before a single physical pop."""
    if u is not None:
        if u not in (0, 1) or not enabled(s):
            raise ValueError("pin cannot be edited in this state")
        j = 1 if u else (4 if n % 9 == 0 and s.ones[0] != 2 else 2)
        s = fifo.State(s.write, (j,) + s.ones[1:])
    return fifo.pop(s) if s.ones else s


def phase(w):
    """Scan the input once. No execution of incoming raw commands."""
    s = fifo.scan(0, w)
    if s not in CATALOGUE or CATALOGUE.index(s) not in CODES_BY_PHASE[0]:
        raise ValueError("unadmitted initial FIFO")
    return CODES_BY_PHASE[0].index(CATALOGUE.index(s))


def board(w, visits, *, future="", backend="auto"):
    if visits < 1:
        raise ValueError("invalid horizon")
    i = phase(w)
    y = pin.supply(tuple(COMMANDS[j % 9] for j in range(visits)), future, backend)
    return Row(y+word(PHASES[i], WIDTHS[i]), -len(y))


@dataclass(frozen=True)
class Report:
    backend: str
    ticks: int
    states: tuple
    sent: str
    delivered: str


def replay(w, visits, *, flips=(), future="", backend="auto"):
    """Sample a single physical orbit including the entire 38-bit crossing."""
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
    expected = fifo.scan(0, w)
    states, sent, delivered = [], "", ""
    for j, bits in enumerate(raw[::2]):
        i = CODES[taps(bits)]
        actual = CATALOGUE[CODES_BY_PHASE[j % 9][i]]
        if actual != expected or not bits.startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("FIFO", j, i, expected, actual))
        states.append(actual)
        if j == visits:
            break
        packet = raw[2*j+1]
        if packet != word(pin.MESSAGES[i], 38):
            raise AssertionError(("message", j, packet))
        if enabled(actual) and int(packet[0]) != (actual.ones[0] == 1):
            raise AssertionError(("wrong decision", j, packet[0]))
        sent += packet[0]
        bit = int(packet[0]) ^ (j in changes)
        delivered += str(bit)
        expected = step(actual, j, bit if j in changes else None)
    return Report(engine, visits*pin.PERIOD, tuple(states), sent, delivered)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", nargs="?", default="0000101000")
    cli.add_argument("--visits", type=int, default=4)
    cli.add_argument("--flip", type=int, nargs="*", default=[])
    args = cli.parse_args()
    print(replay(args.word, args.visits, flips=args.flip, future="1011001"))
