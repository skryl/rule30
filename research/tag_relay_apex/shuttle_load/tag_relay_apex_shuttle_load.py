"""Literal X/Y input for the stationary Bobbin FIFO."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.tag_relay_apex.pin import tag_relay_apex_pin as pin
from research.tag_relay_apex.shuttle import tag_relay_apex_shuttle as shuttle
from research.tag_relay_apex.spool.tag_relay_apex_spool import CODES, taps


BACK = (3, 10, 9, 10, 10, 0, 12, 10, 10, 14, 8, 10, 10, 11, 5, 15)
SPIN = (8, 3, 14, 0)
WAITING = 10


def rotate(i, n):
    return SPIN[(SPIN.index(i)+n) % 4] if i in SPIN else i


def response(width, j, u, landing):
    """One instruction. Only the single literal u is input data."""
    if landing == 11:
        return rotate(8, j+1-width)
    i = BACK[landing]
    if u == "1":
        if i == WAITING:
            return 12 if (1-j) % 5 == 2 else 9
        if i in (9, 12):
            pair = {4: (15, 11), 2: (0, 14)}.get((2-j) % 5, (8, 3))
            return rotate(pair[i == 12], j+1-width)
    return rotate(i, 1)


def loader(width, j, u):
    return tuple(tuple(response(width, j, u, pin.ARRIVE[b][i]) for b in range(2))
                 for i in pin.ENCODE)


def commands(u):
    return tuple(loader(len(u), j, b) for j, b in enumerate(reversed(binary(u)))) + (
        shuttle.COMMANDS*2)


def board(u, visits, *, future="", backend="auto"):
    if visits < 1:
        raise ValueError("positive horizon required")
    period = commands(u)
    tables = tuple(period[n % len(period)] for n in range(visits))
    y = pin.supply(tables, future, backend)
    return Row(y+word(PHASES[WAITING], WIDTHS[WAITING]), -len(y))


def fifo_at(u, n, i):
    if n < len(u):
        return None
    k = n % (len(u)+18)
    slot = max(0, k-len(u)) % 9
    return shuttle.CATALOGUE[shuttle.CODES_BY_PHASE[slot][i]]


@dataclass(frozen=True)
class Report:
    backend: str
    ticks: int
    phases: tuple
    states: tuple
    sent: str
    delivered: str


def replay(u, extra=0, *, flip=None, future="", backend="auto"):
    """Measure all stations and crossings on one cone from the waiting label."""
    visits = len(u)+extra
    if extra < 0 or (flip is not None and flip not in range(len(u))):
        raise ValueError("invalid horizon or loader flip")
    x = board(u, visits, future=future, backend=backend)
    windows = [(0, 0, max(WIDTHS))]
    edits = []
    for j in range(visits):
        date = j*pin.PERIOD+pin.AT
        if j == flip:
            edits.append((date, pin.SITE))
        windows.extend([(date, pin.SITE, 38), ((j+1)*pin.PERIOD, 0, max(WIDTHS))])
    if future:
        windows.insert(-1, (visits*pin.PERIOD, -len(future), len(future)))
    engine, raw = sample(x, windows, backend, flips=edits)
    if future and raw.pop(-2) != future:
        raise AssertionError("lost western continuation")
    phases, states, sent, delivered = [], [], "", ""
    period, expected = commands(u), WAITING
    for j, bits in enumerate(raw[::2]):
        i = CODES[taps(bits)]
        if i != expected or not bits.startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("phase", j, i, expected))
        phases.append(i)
        if j >= len(u):
            states.append(fifo_at(u, j, i))
        if j == visits:
            break
        packet = raw[2*j+1]
        if packet != word(pin.MESSAGES[i], 38):
            raise AssertionError(("crossing", j, i))
        bit = int(packet[0]) ^ (j == flip)
        sent += packet[0]
        delivered += str(bit)
        script = "".join(pin.compile(period[j % len(period)]))
        expected = pin.LIFT[pin.switch.act(script, pin.ARRIVE[bit][i])]
    return Report(engine, visits*pin.PERIOD, tuple(phases), tuple(states), sent, delivered)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("u", nargs="?", default="001001")
    cli.add_argument("--extra", type=int, default=0)
    cli.add_argument("--flip", type=int)
    args = cli.parse_args()
    print(replay(args.u, args.extra, flip=args.flip, future="0011010"))
