"""Two independently editable cyclic tag appends behind a run of 001 blocks."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.cyclic.scan_shuttle.cyclic_scan_shuttle import LANDING, PHASE, RISE, SIGNAL, TAG, wire
from research.cyclic.scan_twin.cyclic_scan_twin import (DIRECT, ENTER, TAKE, as_pair, commands, control, cycle,
                              number, validate)
from research.forward_loom_braid.trio.forward_loom_braid_trio import station
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ARRIVE, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_feedback.five.two_feedback_five import PACKETS

PROGRAM = ("010", "100", "001")
IDLE = "001"
PERIOD = 13172
KEYS = ((0, 0, 2, 2, 3), (0, 0, 3, 4, 2))
FRONT = (DIRECT[3] ^ 1, DIRECT[5] ^ 1)
PINS = {"write": (10, 0), "high": (17, 1), "low": (17, -3)}


def letter(a):
    return "010" if a else "100"


def source(m, initial):
    if m < 0:
        raise ValueError("number of intervening blocks must be nonnegative")
    a, b = as_pair(number(initial))
    return letter(a)+letter(b)+IDLE*m


def store(z):
    a, b = as_pair(z)
    return 2*(1^b^a)+a


def bank(live, z):
    a, b = as_pair(z)
    return z if live else 2*(1-b)+1-a


def pair(z):
    return format(z, "02b")


def live_at(m, j):
    return j % (m+2) < 2


@lru_cache(maxsize=8)
def controller(m, visits, backend="auto"):
    if m < 0 or visits < 1:
        raise ValueError("expected a nonnegative gap and a positive visit count")
    y = ""
    for j in reversed(range(visits)):
        live = live_at(m, j)
        y = wire(KEYS[live], LANDING, 104, RISE, y, backend)
        y = control(((17, 26, FRONT[live]),), y, backend)
    validate(len(y), PERIOD*visits, "western support")
    return y


def board(m, initial, visits, *, east="", right="0", backend="auto"):
    pins = station(*as_pair(store(number(initial))), 1)
    y = controller(m, visits, backend)
    return Row(y+pins+binary(east), -len(y), right=right)


def flips(m, visits, changes):
    result = set()
    for k, pin in changes:
        if pin not in PINS or k not in range(visits):
            raise ValueError("use an existing visit and write, high or low")
        if pin == "write" and not live_at(m, k):
            raise ValueError("write selects a live append")
        dt, i = PINS[pin]
        event = PERIOD*k+dt, i
        if event in result:
            raise ValueError("duplicate edit")
        result.add(event)
    return sorted(result)


def windows(visits):
    for j in range(visits):
        t = PERIOD*j
        yield t, 0, 11
        yield t, -26, 26
        yield t+6, 3, 1
        yield t+8, -4, 7
        yield t+10, -2, 3
        yield t+17, -9, 11
        yield t+17, -34, 25
        for i in range(10):
            at = t+35+13*i
            x = -16-6*i
            yield at, x-19, 19
            if not i % 2:
                yield at, x, 8
            if i == 4:
                yield t+93, -45, 7
        yield t+165, -76, 8
        yield t+181, -82, 8
        yield t+199, -94, 11
        yield t+PERIOD-11, 10, 11
    yield PERIOD*visits, 0, 11


@dataclass(frozen=True)
class Visit:
    tick: int
    seen: str
    pin: str
    committed: str
    append: str
    pending: str


def replace_pending(data, z):
    """Diagnostic only. Rewrite the two live letters in FIFO order."""
    blocks = [data[i:i+3] for i in range(0, len(data), 3)]
    positions = [i for i, s in enumerate(blocks) if s != IDLE]
    validate(len(positions), 2, "live occupancy")
    for k, value in zip(positions, as_pair(z)):
        blocks[k] = letter(value)
    return "".join(blocks)


def decode(views, m, initial, visits, changes):
    data = source(m, initial)
    z = number(initial)
    for k in range(visits):
        a, b = as_pair(z)
        live = live_at(m, k)
        validate(next(views), station(*as_pair(store(z)), 1), ("station", k))
        validate(next(views), word(FRONT[live], 26), ("contact", k))
        first, row8, row10 = next(views), next(views), next(views)
        raw = first+row8[6]+row8[0]
        validate(raw, data[:3], ("head", k))
        rest = data[3:]
        for app in PROGRAM:
            data = data[1:]+(app if data[0] == "1" else "")
        validate(data, rest+row8[6]+row10[2]+row10[0], ("literal step", k))
        if live:
            z = 2*b+(1-a)
        if (k, "write") in changes:
            z ^= 1
        pins = next(views)
        contact = bank(live, z)
        validate(pins, station(*as_pair(contact), 1), ("bank", k))
        committed = pins[10]+pins[6]
        for pin, mask in (("high", 2), ("low", 1)):
            if (k, pin) in changes:
                contact ^= mask
        z = bank(live, contact)  # The idle encoding is its own inverse.
        if any((k, pin) in changes for pin in PINS):
            data = replace_pending(data, z)
        validate(next(views), word(ENTER[2], 25), ("entry", k))
        path = list(cycle(KEYS[live], TAKE[contact]))
        for i, (_, width, q) in enumerate(commands(KEYS[live])):
            validate(next(views), word(q, width), ("command", k, i))
            if not i % 2:
                validate(next(views), word(PACKETS[path[i//2]], 8), ("packet", k, i))
            if i == 4:
                row93 = next(views)
                output = row93[4]+row93[6]+row93[0]
                validate(output, data[-3:], ("complete append", k))
        w = store(z)
        validate(next(views), word(PACKETS[TAG[w]], 8), ("tag", k))
        validate(next(views)[:len(SIGNAL[w])], SIGNAL[w], ("outlet", k))
        ph = PHASE[w]
        for index in (ph, ARRIVE[ph]):
            expected = packet(index)
            validate(next(views)[:len(expected)], expected, ("flight", k, index))
        yield Visit(k*PERIOD, raw, row10[2], committed, output, pair(z))
    validate(next(views), station(*as_pair(store(z)), 1), "last station")
    validate(next(views, None), None, "window count")


def replay(m, initial="00", *, visits=None, changes=(), east="", right="0", backend="auto"):
    """Run the complete board once. Changes are diagnostic flips after sampling."""
    if visits is None:
        visits = m+4
    changes = tuple(changes)
    events = flips(m, visits, changes)
    row = board(m, initial, visits, east=east, right=right, backend=backend)
    engine, values = sample(row, windows(visits), backend, flips=events)
    return engine, tuple(decode(iter(values), m, initial, visits, set(changes)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("gap", type=int)
    parser.add_argument("initial", help="two live payloads in FIFO order")
    parser.add_argument("--visits", type=int)
    parser.add_argument("--flip", action="append", default=[], metavar="VISIT:PIN",
                        help="zero-based visit and write, high or low")
    args = parser.parse_args()
    try:
        changes = []
        for change in args.flip:
            k, pin = change.split(":")
            changes.append((int(k), pin))
        engine, trace = replay(args.gap, args.initial, visits=args.visits, changes=changes)
    except ValueError as exc:
        parser.error(str(exc))
    print("Start", source(args.gap, args.initial))
    print("  tick   head   pin   bank   append   pending")
    for v in trace:
        print(f"{v.tick:6d}    {v.seen}     {v.pin}     {v.committed}      {v.append}        {v.pending}")
    print(engine)


if __name__ == "__main__":
    main()
