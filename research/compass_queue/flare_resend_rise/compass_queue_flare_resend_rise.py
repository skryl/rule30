"""A Flare orbit can build a new entrance thirteen sites farther east.

The all-continuations check allows a free eastern neighbor on every
tick. The replay follows one actual installation with a blank east.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end, natural
from research.compass_queue.flare_port.compass_queue_flare_port import advance
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SHIELD = {3, 35, 99, 163, 227, 259, 291, 355, 419, 483}
UPPER = 0xF0737
SEED = 0x10CEE78


def neutral(z):
    protected = (z & 1023) == 0x25A and ((z >> 10) & 511) in SHIELD
    return bool((z >> 9) & 1) and not protected


def check():
    """Track 26 actual sites forward, pruning the three successes."""
    words = set(range(120, 1 << 26, 512))
    pending = {}
    for i in range(1, 76):
        words = advance(words, i-1, 26)
        if i % 11 == 9:
            words = {z for z in words if neutral(z)}
        elif i in (29, 40):
            words = {z for z in words if (z & 0x3FFFFF) != UPPER}
        else:
            continue
        pending[i] = len(words)
    if words:
        raise AssertionError("unresolved continuations")
    return pending


def install(n):
    return Row(f"{SEED:025b}"[::-1], 9+13*natural(n), LEFT)


@dataclass(frozen=True)
class Reading:
    start: int
    new_entrance: int
    packet_completions: tuple
    first_upper: int
    first_lower: int
    first_00_end: int
    first_spatial: int
    backend: str


def replay(n, backend="auto"):
    x = install(n)
    a = x.start
    end = 293+26*n
    queries = [(i, j, w) for i in range(end+1) for j, w in ((-2, 5), (a-6, 33))]
    name, bits = sample(x, queries, backend)
    windows = bits[::2]
    words = bits[1::2]
    now = [int(u[6:][::-1], 2) for u in words]
    if not all(neutral(now[i]) for i in range(9, 76, 11)):
        raise AssertionError("not neutral")
    aligned = [t for t in (7, 18, 29, 40) if now[t] & 0x3FFFFF == UPPER]
    if aligned != [40]:
        raise AssertionError(("aligned windows", aligned))

    def first_pulse(shift, start):
        return next(i for i in range(start, end+1)
                    if all(words[i][shift+j] == "0" for j in (0, 3, 15, 16)))

    upper = first_pulse(13, 40)
    lower = first_pulse(0, 0)
    packets = tuple(t+1 for t in range(40, upper) if words[t][27:33] == "111101")
    trace = "".join(w[-1] for w in windows)
    first = first_end(trace, "00")
    spatial = next(i for i, w in enumerate(windows) if w[:4] == "0011")
    if (packets != (102, 146, 190, 236) or (upper, lower) != (236, 262)
            or first != first_break(trace) or first != 292+26*n or spatial != first+1):
        raise AssertionError((packets, upper, lower, first, spatial))
    return Reading(a, a+13, packets, upper, lower, first, spatial, name)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--station", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        print("Unresolved prefixes", check())
    print(replay(args.station, args.backend))
