"""Explicit periodic Bell stock for infinite runs with arbitrary finite prefixes."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.lamp_stop import borrow_bell as bell
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PITCH = 12994
PERIOD = 28*PITCH
PORT = -5028


@lru_cache(maxsize=16)
def column(pair, next_pair):
    """At site -28 an entire 28-tick trace uses only two commands."""
    if pair not in ("00", "01", "10", "11") or next_pair not in ("00", "01", "10", "11"):
        raise ValueError("supply two-bit Bell commands")
    row = bell.install((pair, next_pair))
    z = int(row.data[-56:][::-1], 2)
    low = either = 0
    for t in range(28):
        u = (z >> (27-t)) & 3
        low |= (u & 1) << t
        either |= bool(u) << t
        z ^= (z >> 1) | (z >> 2)
    return low, either


def left(low, either, transient=0):
    """Extend one site west. The last 28 phases repeat forever."""
    restart = ((low >> transient) & 1) << (transient+27)
    out = ((low >> 1) | restart) ^ either
    return out, out | low


@lru_cache(maxsize=1)
def stock():
    """One period, indexed from -5,028 westward in the active phase."""
    a, b = column("10", "10")
    for _ in range(5000):
        a, b = left(a, b)
    origin = a, b
    cells = bytearray(PERIOD)
    for i in range(PERIOD):
        cells[i] = 48+(a & 1)
        a, b = left(a, b)
    if (a, b) != origin:
        raise RuntimeError("stock failed to close")
    return cells.decode("ascii")


def install(prefix, *, active=False, east="0"):
    """No replay horizon is passed to this installer.

    Stop extending a finite prefix once both temporal masks repeat across
    the entire transient and we are inside the proved spatial cycle.
    """
    entries = tuple(prefix)
    n = 28*len(entries)
    tail = "10" if active else "00"
    seq = entries+(tail, tail)
    a = b = 0
    for i in range(len(entries)+1):
        x, y = column(seq[i], seq[i+1])
        a |= x << (28*i)
        b |= y << (28*i)
    suffix = bell.install((seq[0],)).data[-28:]
    patch = bytearray()
    phase = 0 if active else 103958
    site = -28
    limit = PORT+(0 if active else 6)
    while site > limit or a >> 28 != a % (1 << n) or b >> 28 != b % (1 << n):
        patch.append(48+(a & 1))
        a, b = left(a, b, n)
        site -= 1
        if site < limit-PITCH*n:
            raise RuntimeError("the proved synchronization bound was exceeded")
    word = stock()
    offset = (PORT-site+phase) % PERIOD
    return Row(patch[::-1].decode("ascii")+suffix, site+1,
               word[offset:]+word[:offset], east)


def replay(prefix, visits, *, active=False, backend="auto"):
    """Inspect every tick through the requested visits to the infinite tail."""
    if visits < 0:
        raise ValueError("negative visit count")
    prefix = tuple(prefix)
    row = install(prefix, active=active)
    end = 28*(len(prefix)+visits)
    engine, raw = sample(row, [(t, -3, 4) for t in range(end+1)], backend)
    pairs = tuple(w[3]+w[0] for w in raw[:-1:28])
    hits = tuple(t for t, w in enumerate(raw) if w.startswith(bell.WORD))
    return engine, row.start, pairs, hits


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("prefix", nargs="*")
    cli.add_argument("--active", action="store_true", help="repeat 10, otherwise repeat 00")
    cli.add_argument("--visits", type=int, default=200)
    args = cli.parse_args()
    name, start, inputs, hits = replay(args.prefix, args.visits, active=args.active)
    print(name, "finite patch starts", start, "period", PERIOD)
    print("first commands", *inputs[:12])
    print(len(hits), "hits, first ten", *hits[:10])
