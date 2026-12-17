"""Sparse single-column clock check and one-site intervention."""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board, calibration
from research.double_relay_bobbin_track.locator.double_relay_bobbin_track_locator import _next, _row
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import prior, rank, start
from research.double_relay_bobbin_track.retry_sparse.double_relay_bobbin_track_retry_sparse import Reader, nominal
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import Program


def accepts(program, g, initial, column):
    """Authenticate the proposed prefix and the final end marker."""
    reader = Reader(program, g)
    for i in range(len(initial)+1):
        a, b = reader.dates(i)
        core, age = start(program, initial[:i])
        if int(column(a)) != calibration(core, a-g, age+a):
            symbol = "1"
        elif int(column(b)) != calibration(core, b-g, age+b):
            symbol = "0"
        else:
            symbol = ""
        if symbol != initial[i:i+1]:
            return False
    return True


def ring(program, g, column, tick):
    """The exact eight-rule test. The input is proposed by the date.
    No call to Program.states or a supplied sequence of commands.
    """
    if len(program.rules) != 8 or min(g, tick) < 0:
        raise ValueError("expected eight rules and nonnegative offset and tick")
    period = Board(0, header(program)).P
    h = tick//period
    w, n = prior(h), rank(h)
    if len(w) > n or n % 8:
        return False
    if tick != period*(launch(3*n, encode("0"))-launch(0, w)):
        return False
    if 1_000_000*Reader(program, g).dates(n)[1] >= tick:
        return False
    return accepts(program, g, w, column) and nominal(program, g, len(w), n, column) == tick


@dataclass(frozen=True)
class Cut:
    date: int
    moving_date: int
    moving_bits: tuple[int, int]
    times: tuple[int, ...]
    changed: tuple[int, ...]
    columns: tuple[tuple[int, ...], tuple[int, ...]]


def replay():
    """On one rule 1 -> 1, intervene only at the first stationary
    sample of generated command 2. Directly evolve through its physical
    eastern crossing. Read both sparse clocks from the actual columns.
    """
    p = Program(("1",))
    core, age = start(p, "1")
    g = len(core)-1
    r = Reader(p, g)
    edit = r.dates(2)[0]
    stop = r.dates(3)[1]
    origin = 2*age+g
    a = b = _row(core, age)
    x, y = [], []
    for t in range(stop+1):
        if t == edit:
            b ^= 1 << (origin+t)
        x.append((a >> (origin+t)) & 1)
        y.append((b >> (origin+t)) & 1)
        a, b = _next(a), _next(b)
    if not (accepts(p, g, "1", x.__getitem__) and accepts(p, g, "1", y.__getitem__)):
        raise AssertionError("initial tape changed")
    times = tuple(nominal(p, g, 1, n, x.__getitem__) for n in range(5))
    changed = tuple(nominal(p, g, 1, n, y.__getitem__) for n in range(5))
    date = times[2]+(r.q.P << 6)
    if date <= stop:
        raise AssertionError("test expects the generated crossing later")
    for _ in range(stop+1, date):
        a, b = _next(a), _next(b)
    site = origin+2*date-edit
    bits = (a >> site) & 1, (b >> site) & 1
    return Cut(edit, date, bits, times, changed, (tuple(x), tuple(y)))


if __name__ == "__main__":
    trial = replay()
    print("stationary edit", trial.date)
    print("physical read", trial.moving_date, "at", trial.moving_date-trial.date,
          "bits", trial.moving_bits)
    print("ordinary clock", trial.times)
    print("edited clock", trial.changed)
