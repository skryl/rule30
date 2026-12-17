"""Stationary passes over live 011/110 blocks for cyclic tag (01, 1, 10)."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.cyclic.scan_trip.cyclic_scan_trip import FINAL, PAIRS, terminal
from research.cyclic.scan_twin.cyclic_scan_twin import (ENTER, TAKE, UNPACK, as_pair, commands, control,
                              cycle, number, validate)
from research.forward_loom_braid.trio.forward_loom_braid_trio import station
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.hidden_tile.holly_nine.hidden_tile_holly_nine import DELAY, SEND
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ARRIVE, FACE, LAND, MESSAGE, clock, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import compile_map

PROGRAM = ("01", "1", "10")
PERIOD = 13065
TAG = (3, 4, 1, 0)
PHASE = (7, 4, 5, 8)
SIGNAL = tuple(word(q, w) for q, w in ((126, 7), (62, 8), (75, 8), (163, 8)))
RISE = (18, 30, 986533194)
LANDING = (11, 21, 239320)


def block(b):
    return "110" if b else "011"


def source(mask, initial):
    """The two live cells give the polarity and head in that order."""
    b, a = as_pair(number(initial))
    return block(a)+"".join(block(int(c)^b) for c in binary(mask))+block(b)


def update(mask, i):
    """The same finite sequence of pair maps runs on every pass."""
    taps = tuple(map(int, binary(mask)))+(0,)
    if i not in range(len(taps)+1):
        raise ValueError("visit outside the pass")

    def apply(x, y):
        if i == 0:
            return 2*(1-y)+x
        if i == 1:
            return 2*(1-(taps[0]^y))+x
        return 2*(x^taps[i-2]^taps[i-1])+y

    return tuple(apply(*as_pair(z)) for z in range(4))


def instruction(f):
    return compile_map(tuple(TAG[f[i]] for i in UNPACK))


def flight(distance, y, backend):
    """Use the ordinary Holly Nine landing with a chosen eastward offset."""
    depth = 1001+distance
    dist = 592+9*depth
    date = 511+10*depth
    y = load(LAND, y, backend)
    y = preload(y, 449, clock(), backend)
    rim = tuple(stock(13+11*t-dist-2)+2*stock(13+11*t-dist-1) for t in range(101))
    y = preload(y+word(FACE, 585)[:583], date, rim, backend)
    plate = "".join(str(stock(13+i)) for i in range(-dist-2, -24))
    y = preload(y+plate+word(0xbbab41, 24), 640, (0,), backend)
    return load(SEND, y+"0"*1280, backend)


def wire(keys, landing, distance, rise, target, backend):
    y = control((landing,), target, backend)
    y = flight(distance, y, backend)
    y = control((rise,), y, backend)
    y = preload(y, 16, tuple(map(int, PAIRS)), backend)+word(FINAL, 22)
    return control((ENTER, *commands(keys)), y, backend)


@lru_cache(maxsize=8)
def controller(mask, visits, backend="auto"):
    if visits < 1:
        raise ValueError("expected at least one visit")
    plan = tuple(instruction(update(mask, i)) for i in range(len(mask)+2))
    y = ""
    for k in reversed(range(visits)):
        y = wire(plan[k % len(plan)], LANDING, 95, RISE, y, backend)
    validate(len(y), PERIOD*visits, "finite support")
    return y


def board(mask, initial, visits, *, east="", right="0", backend="auto"):
    pins = station(*as_pair(number(initial)), 1)
    y = controller(mask, visits, backend)
    return Row(y+pins+binary(east), -len(y), right=right)


def windows(visits):
    for k in range(visits):
        t = PERIOD*k
        yield t, 0, 11
        yield t, -25, 25
        for i in range(10):
            j = -7-6*i
            at = t+18+13*i
            yield at, j-19, 19
            if not i % 2:
                yield at, j, 8
        yield t+148, -67, 8
        yield t+148, -89, 22
        yield t+164, -73, 8
        yield t+164, -103, 30
        yield t+182, -85, 11
        depth = 1096
        for d in range(11):
            yield t+182+1398+10*depth+9*d, -85+depth-835+11*d, 1
        yield t+182+1847+10*depth, -85+depth-971, 24
        yield t+13054, 10, 11
        yield t+13054, -11, 21
    yield PERIOD*visits, 0, 11


@dataclass(frozen=True)
class Visit:
    tick: int
    pair: str
    seen: str
    sent: str
    delay: int
    returned: str


def decode(views, mask, initial, visits, edit):
    """Check real commands and packets against independently stepped tag data."""
    z = number(initial)
    data = source(mask, initial)
    n = len(mask)+2
    pending = []
    for k in range(visits):
        pair = format(z, "02b")
        validate(next(views), station(*as_pair(z), 1), ("station", k))
        validate(next(views), word(ENTER[2], 25), ("entry", k))
        f = update(mask, k % n)
        keys = instruction(f)
        path = list(cycle(keys, TAKE[z]))
        for i, (_, width, q) in enumerate(commands(keys)):
            validate(next(views), word(q, width), ("drive", k, i))
            if not i % 2:
                validate(next(views), word(PACKETS[path[i//2]], 8), ("packet", k, i))
        z = f[z]
        held = next(views)
        validate(held, word(PACKETS[TAG[z]], 8), ("read packet", k))
        validate(next(views), word(FINAL, 22), ("gate", k))
        seen = "".join(held[i] for i in (4, 1, 2))
        validate(seen, data[:3], ("tag head", k))
        if k >= n:
            validate(seen, pending[k-n], ("next pass", k))
        signal = next(views)
        validate(signal[:len(SIGNAL[z])], SIGNAL[z], ("outlet", k))
        sent = signal[:3]
        rest = data[3:]
        for app in PROGRAM:
            data = data[1:]+(app if data[0] == "1" else "")
        validate(data, rest+sent, ("three literal deletions", k))
        if not k and edit:
            # The sample is pre-edit. Both diagnostics yield the opposite
            # logical block on the return, even for a one-cell intervention.
            z ^= 2
            data = rest+block(z >> 1)
        pending.append(data[-3:])
        validate(next(views), word(RISE[2], 30), ("rise", k))
        ph = PHASE[z]
        validate(next(views)[:len(packet(ph))], packet(ph), ("departure", k))
        bits = "".join(next(views) for _ in range(11))
        validate(bits.find("0"), DELAY[ph], ("first low", k))
        validate(next(views), word(MESSAGE[ph], 24), ("receiver", k))
        ret = packet(ARRIVE[ph])
        validate(next(views)[:len(ret)], ret, ("arrival", k))
        validate(next(views), word(LANDING[2], 21), ("landing", k))
        yield Visit(PERIOD*k, pair, seen, sent, bits.find("0"), format(z, "02b"))
    validate(next(views), station(*as_pair(z), 1), "last station")
    validate(next(views, None), None, "window count")


def replay(mask, initial="00", *, visits=None, edit=None, east="", right="0", backend="auto"):
    """One unbroken orbit. Optional edits change tick 164 only, after sampling."""
    if visits is None:
        visits = 2*(len(mask)+2)
    if edit not in (None, "cell", "block") or (edit and number(initial) >= 2):
        raise ValueError("edits take 'cell' or 'block' and require initial polarity zero")
    flips = [(164, -73)] if edit else []
    if edit == "block":
        flips.append((164, -71))
    row = board(mask, initial, visits, east=east, right=right, backend=backend)
    engine, views = sample(row, windows(visits), backend, flips=flips)
    return engine, tuple(decode(iter(views), mask, initial, visits, edit))


@lru_cache(maxsize=2)
def three_control(backend):
    return wire(terminal(), (10, 19, 340731), 88, (7, 13, 308), "", backend)


def three(initial, *, right="0", backend="auto"):
    """Return the original three-way Trip signatures to the same station."""
    z = number(initial)
    y = three_control(backend)
    validate(len(y), 12983, "three-way support")
    row = Row(y+station(*as_pair(z), 1), -len(y), right=right)
    engine, values = sample(row, [(164, -73, 3), (171, -79, 11), (12983, 0, 11)], backend)
    validate(values[0], ("011", "110", "000", "000")[z], "rails")
    phase = packet((4, 2, 1, 1)[z])
    validate(values[1][:len(phase)], phase, "phase")
    result = ("00", "01", "11", "11")[z]
    validate(values[2], station(*as_pair(number(result)), 1), "return")
    return engine, values[0], result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mask", help="read-only binary mask, possibly empty")
    parser.add_argument("initial", help="two station bits, polarity then head")
    parser.add_argument("--visits", type=int, help="default two complete passes")
    parser.add_argument("--edit", choices=("cell", "block"))
    args = parser.parse_args()
    try:
        engine, trace = replay(args.mask, args.initial, visits=args.visits, edit=args.edit)
    except ValueError as exc:
        parser.error(str(exc))
    print("To start", source(args.mask, args.initial))
    print(" tick   pair  head  sent  delay  returned")
    for v in trace:
        print(f"{v.tick:6d}    {v.pair}   {v.seen}   {v.sent}     {v.delay:2d}        {v.returned}")
    print(engine)


if __name__ == "__main__":
    main()
