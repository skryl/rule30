"""A five-input Rule 30 gate writes a stationary period-18 alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.lamp_stop import borrow_toggle_fork as fork
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse

PERIOD = 8370
PORT = -29
SITE = -8
STAMP = f"{0x37:07b}"[::-1]
BODY = (0xA46A, 0x2AA6A)
CARDS = ((8, 0xBBB0, 12, 0xD10), (13, 0x3BB8EFF, 16, 0x901))


def left(a, b):
    out = ((a >> 1) | ((a & 1) << 17)) ^ b
    return out, out | a


@lru_cache(maxsize=1)
def columns():
    """Two temporal masks at site -18, then one mask per site to the west."""
    a, b = 0x3AE5E, 0x3AF7E
    trace = []
    for _ in range(11+PERIOD):
        trace.append(a)
        a, b = left(a, b)
    if (a, b) != (199279, 257007):
        raise AssertionError("periodic exterior did not close")
    return trace


def reference(phase, i):
    """One bit of the 8,370-site background, anchored at site -29."""
    return columns()[11+(PORT-i) % PERIOD] >> (phase % 18) & 1


def cutoff(ticks):
    """Move the seam only past the first synchronizing 010 at each tick."""
    j = PORT
    for t in range(ticks):
        while (reference(-t, j), reference(-t, j-1), reference(-t, j-2)) != (0, 1, 0):
            j -= 1
        j -= 3
    return j


def target(time):
    """Terminal strip from the synchronization seam through the contact date."""
    if time < 0:
        raise ValueError("negative contact time")
    ticks = time+21
    seam = cutoff(ticks)
    a = columns()
    data = "".join(str(reference(0, i) if i <= PORT else a[-18-i] & 1)
                   for i in range(seam+ticks+1, -17))
    data += f"{BODY[0]:018b}"[::-1]
    for d, p, w, x in CARDS:
        clock = "".join(str((p >> (2*i)) & 3) for i in range(d))
        data = _inverse(data, d, clock)[3*d:]+f"{x:0{w}b}"[::-1]
    data = data[:-1]
    if not data.endswith(f"{0x9018858:031b}"[::-1]):
        raise AssertionError("unexpected contact patch")
    if seam+1+len(data) != 7-time:
        raise AssertionError("wrong aperture")
    west = "".join(str(reference(-ticks, seam-i)) for i in range(PERIOD))
    return Row(data, seam+1, west)


@lru_cache(maxsize=16)
def receiver(time):
    """Common western initialization. No choice of input or replay horizon."""
    if time and time < 14:
        raise ValueError("flight must last at least fourteen ticks")
    pad = target(time)
    if time:
        data = _inverse(pad.data, time, "0"*(time-4)+"3211")[3*time:]
        return Row(data, pad.start, pad.left)
    return pad


def install(bit, *, east="0"):
    """A single bit at site 7, arbitrary eastern stock."""
    if bit not in (0, 1):
        raise ValueError("binary bit required")
    r = receiver(0)
    return Row(r.data+str(int(bit)), r.start, r.left, east)


def layout(inputs, n=0, *, east="0"):
    if len(inputs) != 5 or set(inputs)-{"0", "1"}:
        raise ValueError("five literal inputs in B G H D L order")
    t = fork.date(18*n)
    r = receiver(t)
    return Row(r.data+"0"*(2*t-8)+"10"+inputs+"10", r.start, r.left, east)


@dataclass(frozen=True)
class Result:
    engine: str
    contact: int
    marks: tuple[int, ...]
    alarms: tuple[int, ...]
    data: str


def observe(row, contact, visits=12, *, flip=None, backend="auto"):
    if visits < 1 or contact < 0:
        raise ValueError("positive visit count and nonnegative arrival required")
    first = contact+21
    end = first+18*visits
    windows = [(t, -24, 32) for t in range(end)]
    engine, words = sample(row, windows, backend, flip=flip)
    marks = tuple(t for t, w in enumerate(words) if w.startswith(STAMP))
    alarms = tuple(t for t in marks if words[t][SITE+24] == "1")
    return Result(engine, int(words[contact][-1]), marks, alarms,
                  "".join(w[SITE+24] for w in words[first::18]))


def replay(inputs, n=0, visits=12, *, change=None, east="0", backend="auto"):
    edit = None if change is None else (change, fork.sign_site(18*n, change))
    return observe(layout(inputs, n, east=east), fork.date(18*n), visits,
                   flip=edit, backend=backend)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("inputs", help="five binary digits B G H D L")
    cli.add_argument("--n", type=int, default=0, help="36-tick delay increments")
    cli.add_argument("--visits", type=int, default=12)
    cli.add_argument("--change", type=int, help="flip the flying sign at this tick")
    args = cli.parse_args()
    print("contact", 14+36*args.n, "first record", 35+36*args.n, "period", PERIOD)
    print(replay(args.inputs, args.n, args.visits, change=args.change))
