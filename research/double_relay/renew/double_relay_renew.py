"""Two generated FIFO digits select a new round or an actual empty queue."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.badge.double_relay_badge import instructions, label, reports
from research.double_relay.dial.double_relay_dial import _select, orient
from research.double_relay.port_admission.double_relay_port_admission import A, B, LABELS, TARGET, _pack, _pair
from research.double_relay.port_fresh.double_relay_port_fresh import start
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import install as seed, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary

# Entries for 01, 11, 10, 00. An empty replacement drains the queue.
BOTH = ("", "11", "", "")
PERIOD = 19698


def validate(route):
    if len(route) != 4 or any(z not in LABELS for z in route):
        raise ValueError("expected four restart words of length zero or two")


def source(later, route=BOTH):
    validate(route)
    rules = ["1", "0", "1", "0"]+[""]*len(binary(later))+["1", A, B, "1"]
    for i, z in enumerate(TARGET):
        output = route[_pack(z)-1]
        restart = start(later, output) if output else ""
        rules.append("" if i in (2, 3) else "0"*(5-i)+restart)
    return Program(tuple(rules))


def cycle(digits, route=BOTH):
    """All four choices share this schedule. There is no run-dependent branching."""
    validate(route)
    width = len(binary(digits))+14
    steps = []
    for p in range(width):
        words = tuple(orient(z, p) for z in LABELS[1:])
        mask = int("".join(_select(z, digits, p) for z in words), 2)
        move = tuple(_pack(route[_pack(z)-1] if p+1 == width else orient(z, p+1))
                     for z in words)
        steps.append((mask, (0,)+move))
    return tuple(steps)


def passes(initial, later, count, route=BOTH):
    _natural(count)
    if not count or len(initial) != len(later):
        raise ValueError("expected equal word lengths and at least one step")
    a, b = cycle(initial, route), cycle(later, route)
    plan = (a+b*(1+count//len(a)))[:count+1]
    yield table(range(5))
    for (m, move), (n, _) in zip(plan, plan[1:]):
        for command in instructions(m, move, n):
            yield table(command)


@lru_cache(maxsize=3)
def _tape(initial, later, count, route, backend):
    return tape(passes(initial, later, count, route), backend)


def install(initial, later, count, pair="11", *, route=BOTH, backend="auto"):
    _pair(pair)
    stock = _tape(initial, later, count, tuple(route), backend)
    q = label(cycle(initial, route)[0][0], _pack(pair))
    return Installation(seed(stock, q), 10, 3*count)


def diagnostic(r, k, choice):
    """A and B change a written decision. Occupancy replaces the round entry."""
    _natural(r, k)
    start_tick = PERIOD*(r+14)*k
    if choice == "occupancy":
        return start_tick+659, -303
    if choice in ("A", "B"):
        return start_tick+PERIOD*(4 if choice == "A" else 5)+663, -301
    raise ValueError("expected A, B or occupancy")


@dataclass(frozen=True)
class Trace:
    hits: tuple[tuple[int, int | None], ...]
    # Physical values sampled before an optional edit at each date.
    occupied: str
    contact: str

    @property
    def text(self):
        return "".join("-" if b is None else str(b) for _, b in self.hits)

    @property
    def first(self):
        return next((t for t, b in self.hits if b is None), None)


def observe(part, *, flip=None, backend="auto"):
    if flip is not None and not 0 <= flip[0] < part.end:
        raise ValueError("diagnostic is outside the observation interval")
    # Read the full column. Additional snapshots check the independent raw pins.
    windows = []
    for t in range(part.end):
        windows.append((t, -500, 1))
        if t % PERIOD == 659:
            windows.append((t, -303, 4))
    bits = iter(sample(part.row, windows, backend, flip=flip)[1])
    contact, occupied, column = [], [], []
    for t in range(part.end):
        column.append(next(bits))
        if t % PERIOD == 659:
            patch = next(bits)
            contact.append(patch[0])
            occupied.append(patch[3])
    return Trace(tuple(reports(column)), "".join(occupied), "".join(contact))


def reference(initial, later, count, pair, route=BOTH):
    trace = source(later, route).states(start(initial, pair), count-1)
    return "".join(w[:1] or "-" for _, w in trace).ljust(count, "-")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("initial", nargs="?", default="1")
    cli.add_argument("later", nargs="?", default="0")
    cli.add_argument("--pair", choices=LABELS[1:], default="11")
    cli.add_argument("--round", type=int, default=0)
    cli.add_argument("--edit", choices=("A", "B", "occupancy"))
    cli.add_argument("--count", type=int)
    args = cli.parse_args()
    r = len(args.initial)
    count = args.count if args.count is not None else (r+14)*(args.round+1)+1
    if r != len(args.later) or count < 1 or args.round < 0:
        cli.error("expected equal lengths, nonnegative round and positive count")
    if args.edit in ("A", "B") and args.pair != "11":
        cli.error("the written-digit trial starts on 11")
    if args.edit == "occupancy" and args.pair != "11" and not args.round:
        cli.error("wait until the first empty command before reactivating this pair")
    flip = diagnostic(r, args.round, args.edit) if args.edit else None
    if flip and flip[0] >= count*PERIOD:
        cli.error("the edit is outside the observed prefix")
    part = install(args.initial, args.later, count, args.pair)
    obs = observe(part, flip=flip)
    if not flip and obs.text != reference(args.initial, args.later, count, args.pair):
        raise AssertionError("ordinary source mismatch")
    print("Flip", flip, "first empty report", obs.first)
    print("At -500", obs.text)
    print("At -300", obs.occupied, "(sampled before any same-tick edit)")
