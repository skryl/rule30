"""Finite probes of geometric Rail holds on the original Queue rows.

An east-moving width-W word above a blank right tail returns after
2**W ticks. Each successive bit has at worst twice the period of the
higher bits, since its change is their OR. For a block date divisible
by 2**W, the actual shifted clock can therefore be sampled by going
back just A ordinary ticks. The independent master windows use the
forward light-cone runner at reduced dates.
"""

from dataclasses import dataclass
from itertools import product
from math import factorial

from research.compass_queue.overview.compass_queue import encode, launch
from research.compass.tally.compass_tally import evolve
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row


def previous(word, width):
    """One inverse moving-frame step. Bit 0 is the westernmost."""
    if width < 0 or not 0 <= word < 1 << width:
        raise ValueError("invalid moving word")
    x = 0
    for i in reversed(range(width)):
        x = (x << 1) | (((word >> i) & 1) ^ bool(x & 3))
    return x


def canonical(states, age):
    if states < 1 or age < 0:
        raise ValueError("expected positive state count and nonnegative age")
    n = 2 * states
    return age if age < n else n + (age - n) % factorial(n)


def effect(state, accept, ordinary, hold, at, steps):
    """Record acceptance at any state before a transition in the block."""
    seen = False
    for t in range(steps):
        seen |= bool(accept[state])
        state = (hold if t == at else ordinary)[state]
    return state, seen


def compare_holds(states, age):
    """Check every ordinary table, hold table, accepting set and initial state."""
    at = canonical(states, age)
    steps = age + 1 + 2 * states
    tables = tuple(product(range(states), repeat=states))
    count = 0
    for normal, pulse in product(tables, repeat=2):
        for accept in product((0, 1), repeat=states):
            for s in range(states):
                live = effect(s, accept, normal, pulse, age, steps)
                alt = effect(s, accept, normal, pulse, at, steps)
                if live != alt:
                    raise AssertionError("canonical pulse changed the block")
                count += 1
    return count


@dataclass(frozen=True)
class Trace:
    backend: str
    age: int
    lag: int
    frame_width: int
    block_bits: int
    samples: int
    first_ink: int


def replay(program, tape, radius=3, states=2, extra=0, backend="auto"):
    """Compare every one of the crossing windows, including nonblank samples."""
    if min(radius, extra) < 0 or states <= 0:
        raise ValueError("invalid Rail parameters")
    observer = Observer(program)
    age = observer.q.P * launch(0, tape)
    k = 4 * age + 2 * radius + 4 * states + 8 + extra
    date = observer.block(k)
    west, east = -k - radius, len(observer.q.header)
    width = east - west
    if date % (1 << width):
        raise AssertionError("missing clipped return")
    raw = encode(program, tape, backend)
    word = int(cone(raw, west, east)[::-1], 2)
    for _ in range(age):
        word = previous(word, width)

    n = (k + radius) // 2 + 24
    size = 2 * radius + 1
    windows = [(1 + j, 1 + j + west, size) for j in range(n)]
    name, baseline = sample(Row(observer.q.header), windows, backend)
    first = None
    for u, bits in enumerate(baseline):
        t = date + u - age
        lag = t - observer.site(t)
        pulse = observer.site(t) == observer.site(t - 1)
        if pulse != (u == age) or lag != k - (u < age):
            raise AssertionError("incorrect actual hold or site")
        seen = f"{(word >> (k - lag)) & ((1 << size) - 1):0{size}b}"[::-1]
        if seen != bits:
            raise AssertionError((u, seen, bits))
        if first is None and "1" in seen:
            first = u
        word = evolve(word, 1)
    if first is None or first < age + 1 + 2 * states:
        raise AssertionError("no suitable quiet interval")
    return Trace(name, age, k, width, date.bit_length(), n, first)


if __name__ == "__main__":
    for rule, tape in (("", ""), ("", "1"), ("0", "1")):
        trace = replay(Program((rule,)), tape)
        print(rule or "empty", tape or "empty", trace)
        print(compare_holds(2, trace.age), "two-state tables and starts",
              "offset", trace.age, "becomes", canonical(2, trace.age))
