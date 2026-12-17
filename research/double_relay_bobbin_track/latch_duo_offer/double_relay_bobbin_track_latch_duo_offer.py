"""Variable-address raw gate visits on the period-143 Flare medium."""
from dataclasses import dataclass

from research.double_relay_bobbin_track.latch_duo_twin.double_relay_bobbin_track_latch_duo_twin import header
from research.flare.first.flare_first import bit, packed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def address(k):
    return 21+143*k


def tick(k):
    return 11+286*k


def install(offers, *, terminal=None):
    """Each offer is (slot, a, b). The optional terminal is (m,a,b,c,d).

    Select any increasing, nonnegative slots below m. Without a
    terminal the exterior to the right continues the Flare period.
    The installer never evaluates an AND.
    """
    records = list(offers)
    end = terminal[0] if terminal else records[-1][0]+1 if records else 0
    if end < 0:
        raise ValueError("the slot bound must be nonnegative")
    stop = 227+143*end
    raw = [str(bit(38+j)) for j in range(21, stop)]
    last = -1
    for k, a, b in records:
        if not last < k < end or a not in (0, 1) or b not in (0, 1):
            raise ValueError("need increasing slots below the bound and two binary inputs")
        raw[143*k:143*k+2] = [str(1-a), str(b)]
        last = k
    left = "".join(str(bit(58-j)) for j in range(143))
    if terminal:
        return Row("".join(raw)+packed(header(*terminal[1:]), 14), 21, left)
    right = "".join(str(bit(38+stop+j)) for j in range(143))
    return Row("".join(raw), 21, left, right)


def slots(row, through, *, flip=None, backend="auto"):
    """One local read on each 11th tick, truncated at the first high."""
    _, bits = sample(row, [(t, 17, 1) for t in range(0, through+1, 11)],
                     backend, flip=flip)
    n = bits.index("1")+1 if "1" in bits else len(bits)
    return "".join(bits[:n])


def heartbeat(row, through, *, flip=None, backend="auto"):
    """Independent receiver check on one stationary column."""
    _, x = sample(row, [(t, 2, 1) for t in range(through+1)], backend, flip=flip)
    return next((i for i in range(11, len(x)) if x[i] != x[i-11]), None)


@dataclass(frozen=True)
class Visit:
    date: int
    gate: int


def reached(row, dates, *, backend="auto"):
    """Diagnostic sparse reads only. The phase observer needs no labels."""
    trace = []
    for t in dates:
        _, x = sample(row, [(t, 17, 1)], backend)
        trace.append(Visit(t, int(x[0])))
        if x[0] == "1":
            break
    return trace


if __name__ == "__main__":
    visits = [(1, 1, 1), (2, 1, 1), (4, 1, 1), (8, 1, 1)]
    for last in ((9, 1, 1, 1, 1), (9, 1, 0, 1, 1), (9, 0, 0, 1, 0)):
        row = install(visits, terminal=last)
        dates = [tick(k) for k, _, _ in visits]+[440+286*9, 462+286*9]
        print(reached(row, dates), heartbeat(row, dates[-1]+50))
