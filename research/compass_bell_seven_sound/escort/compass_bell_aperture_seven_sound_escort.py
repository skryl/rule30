"""Escort, one terminal flag and a self-timed second decision.

The raw program is executed one pop at a time. The receiver uses
ordinary Rule 30 on finite cones. Those cones exercise the local
protocol, not the full orbit at astronomical Queue ages. The Lean
proof installs it on that orbit for every marked cyclic tag program.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell_seven_sound.tide.compass_bell_aperture_seven_sound_tide import CREST, serial, source
from research.compass_queue.overview.compass_queue import launch
from research.general.drain.drain import Compiler
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET
from research.watch_head.sentry.watch_head_sentry import tick

GUARD = 0x15B6B43A3761B3
REPAIR = "11111101"


def clock(t):
    return CLOCK >> ((12+t) % 13) & 1


def drive(t):
    if t == 130:
        return 0
    if 131 <= t < 139:
        return int(REPAIR[t-131])
    return clock(t)


def column(z, origin, duration):
    """Station and eastern packet, with the low bit at the station."""
    for _ in range(duration+1):
        yield z >> origin & 0x1ffff
        z = tick(z, 0)


def force(z, origin, t, bit):
    """Set a single untouched western ray by left permutivity."""
    actual = list(column(z, origin, t))[-1] & 1
    return z ^ ((actual ^ bit) << (origin-t))


def pair(delay, east=0):
    """Two local cones differ at the delimiter. Both share the guard.

    On the actual Queue, the effective separation is determined by
    the taps. The eastern suffix is unrestricted. The three extra
    western assignments sample different launches in the Lean proof.
    """
    if delay < 210 or east < 0:
        raise ValueError("expected delay >= 210 and nonnegative suffix")
    n = delay+3
    west = sum(((COLUMNS[(41+i) % 533] >> 11) & 1) << (n-i) for i in range(131))
    z = west | (GUARD << (n+1)) | (east << (n+58))
    for t in range(131, delay+1):
        z = force(z, n, t, drive(t))
    flip = 1 << (n-delay)
    z = force(z, n, delay+1, 1-drive(delay+1))
    z = force(z ^ flip, n, delay+2, drive(delay+2)) ^ flip
    z = force(z, n, delay+3, 1-drive(delay+3))
    return z, z ^ flip


def decision(movie, guard):
    """One opening followed by a periodic comparison and a two-tick wait."""
    if guard != GUARD or len(movie) < 142:
        return None
    if movie[129] & 3 != 2 or any(movie[t] & 1 != drive(t) for t in range(139)):
        return None
    for t in range(139, len(movie)-2):
        if movie[t] & 1 != clock(t):
            return t, movie[t+2] & 1 != clock(t+2)
    return None


def exercise(delay=210, east=0):
    n = delay+3
    x, y = pair(delay, east)
    out = []
    for z in x, y:
        movie = tuple(column(z, n, n))
        if any(u & 3 == 2 for u in movie[:129]):
            raise AssertionError("premature delivery")
        if movie[129] >> 1 != PACKET:
            raise AssertionError("packet was not regenerated")
        if movie[139] >> 1 & 2047 != 2040:
            raise AssertionError("repair missed the locking prefix")
        out.append(decision(movie, z >> (n+1) & ((1 << 56)-1)))
        closed = tuple(column(z ^ (1 << (n+57)), n, 130))
        if any(u & 1 != clock(t) for t, u in enumerate(closed)):
            raise AssertionError("tip intervention did not preserve the clock")
        if any(u & 3 == 2 for u in closed[:130]):
            raise AssertionError("blocked tip delivered a packet")
    return tuple(out)


def verify_bands():
    """Recreate the two finite prefix certificates with free continuations."""
    def evolve(start, width, a, b):
        xs = {start}
        count = 1
        for t in range(a, b):
            xs = {tick(z | u << width, drive(t)) % (1 << width)
                  for z in xs for u in (0, 1)}
            changed = 0
            first = min(xs)
            for z in xs:
                changed |= z ^ first
            if changed:
                width = min(width, (changed & -changed).bit_length()+5)
                xs = {z % (1 << width) for z in xs}
            count += len(xs)
        return xs, width, count

    closed, width, a = evolve(GUARD | (1 << 56), 57, 0, 129)
    if width < 1 or any(x & 1 for x in closed):
        raise AssertionError("bad veto certificate")
    repaired, width, b = evolve(PACKET, 16, 129, 139)
    if width < 11 or any(x % 2048 != 2040 for x in repaired):
        raise AssertionError("bad repair certificate")
    return a, b


@dataclass(frozen=True)
class Trial:
    pop: int
    packet: int
    command: int
    flags: int
    phase: int


def deliveries(p, word, packets):
    """Literal Drain and Tide execution up to a finite replay budget."""
    c = Compiler(p)
    target = Target(c.program, c.period-1)
    raw, key = source(target, c.seed(word))
    q = deque(key)
    start = launch(0, key)
    birth = None
    for j in range(60*packets):
        if not q:
            raise AssertionError("the raw flag machine must stay live")
        bit = q.popleft()
        if bit == "0":
            continue
        rule = raw.rules[j % len(raw.rules)]
        if j == 60*c.period-1 and rule != serial(c.seed(word)):
            raise AssertionError("missing boot instruction")
        if j % len(raw.rules) == 60*c.period-13:
            if len(q) != 12 or rule != CREST or birth is not None:
                raise AssertionError("the terminal singleton was not alone")
            birth = j+1
        if j % 120 == 1:
            if birth is None:
                raise AssertionError("flag before terminal write")
            flags = 1+(j-birth-13)//60
            if flags < 1 or "1"+"".join(q) != CREST[1:]+CREST*(flags-1):
                raise AssertionError("malformed flag train")
            age = launch(3*j, CREST[1:]+CREST*(flags-1))-start
            if age % 13 != 3:
                raise AssertionError("broken phase lock")
            yield Trial((birth-48)//60-c.period, j//60, j, flags, age % 13)
        q.extend(rule)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="1")
    parser.add_argument("--packets", type=int, default=4000)
    parser.add_argument("--delay", type=int, default=210)
    args = parser.parse_args()
    p = Target(Program(("1",)), 0)
    print("verified prefix entries", *verify_bands())
    single, train = exercise(args.delay)
    print("local first loss and two-tick decision", single, train)
    for k, trial in enumerate(deliveries(p, args.word, args.packets)):
        print(trial)
        if k == 2:
            break
    else:
        print("end of finite replay")


if __name__ == "__main__":
    main()
