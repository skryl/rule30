"""A finite 101-stock receiver with an arbitrary physical gate-update script."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.post_bugle.double_relay_bobbin_track_post_bugle import Order, lay
from research.double_relay_bobbin_track.post_bugle_flight.double_relay_bobbin_track_post_bugle_flight import HOP, PERIOD, listen
from research.forward_loom.selvedge.forward_loom_selvedge import stock_word
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import WEST, assemble, clocks, install, offset
from research.track_chime.courier.track_chime_courier import SITE, approach, skew


def pack(k, commands, a, b):
    """Encode k positive hops with k−1 ones and one terminating zero."""
    if k <= 0 or a not in (0, 1) or b not in (0, 1) or set(commands)-{"0", "1"}:
        raise ValueError("expected positive distance and binary input")
    return f"{int(a)}{int(b)}"+"1"*(k-1)+"0"+commands


def parse(w):
    if set(w)-{"0", "1"}:
        raise ValueError("expected a binary word")
    a, b = (w+"00")[:2]
    distance, _, commands = w[2:].partition("0")
    return len(distance)+1, commands, int(a), int(b)


def geometry(k, commands):
    t = HOP*k+PERIOD*(len(commands)+1)+482
    c = clocks(t)
    u = t+offset(c)
    return c, u


def extra(t):
    cost = 100+35*(t//6)+24*(t % 6)
    return cost+(24*t-cost) % 101


@lru_cache(maxsize=3)
def control(k, commands, full, backend):
    """The western tape has no argument for the gate or any prefix XOR."""
    c, u = geometry(k, commands)
    width = 3967+(extra(u)+101 if full else 0)
    y = approach(assemble((), c, width, backend), backend)
    for op in reversed(commands+"0"):
        y = lay(Order(invert=op == "1"), y, backend)
    for _ in range(k):
        y = approach(skew(install(9, install(131, y, 0, backend), 0, backend), backend), backend)
    if len(y) != width+u+159+k:
        raise AssertionError("support")
    if full and not y.startswith(stock_word(111-(3966+u+extra(u)), 101)):
        raise AssertionError("western boundary check")
    return y[101:] if full else y


def board(w, *, full=True, backend="auto"):
    """The complete finite encoding, or its exact observation cone."""
    k, ops, a, b = parse(w)
    y = control(k, ops, full, backend)
    return Row(y+f"01{a}0{b}", 160+k-len(y), WEST if full else "0", "0")


@dataclass(frozen=True)
class Result:
    gates: tuple
    hits: tuple
    stock_tick: int
    sites: int


def replay(w, *, edit=None, full=False, backend="auto"):
    """Test all observed starts through the terminal release and two stock periods."""
    k, ops, a, b = parse(w)
    if edit is not None and not 0 <= edit <= len(ops):
        raise ValueError("diagnostic edit must target a visit from 0 through program length")
    x = board(w, full=full, backend=backend)
    _, u = geometry(k, ops)
    t0 = HOP*k
    times = {t0+PERIOD*i for i in range(len(ops)+2)}
    release = u+662

    def points():
        for t in range(release+202):
            if t in times:
                yield t, 160, 5
            yield t, SITE, 1

    flips = () if edit is None else ((t0+PERIOD*edit, 164),)
    _, raw = sample(x, points(), backend, flips=flips)
    gates = tuple(z for z in raw if len(z) == 5)
    column = "".join(z for z in raw if len(z) == 1)
    hits = listen(column)
    if hits != listen(column, dense=True):
        raise AssertionError("inconsistent detectors")
    if any(int(column[t]) != stock(111+SITE+10*t) for t in range(release, release+202)):
        raise AssertionError("wrong terminal stock")
    value = a & b
    expected = []
    for i, op in enumerate(ops+"0"):
        if gates[i] != "0110"+str(value):
            raise AssertionError(("gate", i, gates[i]))
        value ^= i == edit
        if i and value:
            expected.append(t0+PERIOD*(i-1)+482)
        value ^= int(op)
    if gates[-1] != "0110"+str(value) or hits != tuple(expected):
        raise AssertionError((gates, hits, expected))
    return Result(gates, hits, release, len(x.data))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="11001")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    print(replay(args.word, edit=args.edit, full=args.full))
