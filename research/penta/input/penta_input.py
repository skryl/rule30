"""Stationary and moving Rule 30 alarm receivers with external input.

For Listen the local latch reads one arriving bit and its own history.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.hidden_tile.overview.hidden_tile import WORDS
from research.general.orbits.orbits import EXE, cone
from research.penta.cord.penta_cord import wired
from research.penta.difference.penta_difference import BURST, beat
from research.general.rule30.rule30 import Row

PIN = 179
PROBE = -7
SIGNATURE = 0x1BAFEA
GROUND = Row("", 90, WORDS[0][::-1], WORDS[0])


class Trace(NamedTuple):
    column: str
    writes: tuple
    opportunities: tuple

    @property
    def end(self):
        pos = self.column.find(BURST)
        return None if pos < 0 else pos + len(BURST) - 1

    @property
    def mismatch(self):
        return next((t for t, bit in enumerate(self.column) if bit != beat(t)), None)


def observe(through, *, writes=(), incoming=None):
    """Inject triples (tick, site, value) after ordinary updates.

    If incoming is given, its positive ticks are the high wire pulses
    for the self-timed branch. It can coexist with diagnostic writes.
    """
    if through < 0:
        raise ValueError("negative duration")
    schedule = {}
    for t, x, bit in writes:
        if t <= 0 or bit not in (0, 1):
            raise ValueError("positive tick and single bit required")
        if t <= through:
            schedule.setdefault(t, []).append((x, int(bit)))
    arrivals = set(() if incoming is None else incoming)
    if any(t < 1 for t in arrivals):
        raise ValueError("the wire starts empty")
    left, right = PROBE-through, PIN+through+1
    for t, entries in schedule.items():
        for x, _ in entries:
            left = min(left, x-t)
            right = max(right, x+t+1)
    row = int(cone(GROUND, left, right)[::-1], 2)
    data, changes, opportunities = [], [], []
    recent, held = 0, False
    for t in range(through+1):
        if t:
            row ^= (row >> 1) | (row >> 2)
            for x, bit in schedule.get(t, ()):
                shift = x-left-t
                row = (row & ~(1 << shift)) | (bit << shift)
                changes.append((t, x, bit))
            if incoming is not None:
                held |= t in arrivals
                if recent == SIGNATURE:
                    opportunities.append(t)
                    if held:
                        row |= 1 << (PIN-left-t)
                        changes.append((t, PIN, 1))
                    held = False
        data.append(str((row >> (PROBE-left-t)) & 1))
        recent = (2*recent + ((row >> (PIN-left-t)) & 1)) & 0xffffff
    return Trace("".join(data), tuple(changes), tuple(opportunities))


def plan(bits, *, moving=False):
    """Whole-bit assignments at each scheduled contact, including lows."""
    period = 170 if moving else 442
    out = []
    for k, b in enumerate(bits):
        if b not in ("0", "1"):
            raise ValueError("expected a binary word")
        t = period*(k+1)
        out.append((t, PIN+t if moving else PIN, int(b)))
    return out


def shift(send, site, through, *, hold=False):
    """Unit-speed external transport of positive emissions.

    send and site are lists, one entry per positive emission. The
    optional hold is the clocked wire from Input.Line.
    """
    if len(send) != len(site) or through < 0:
        raise ValueError("supply paired sends and sites and nonnegative duration")
    pushes = {}
    for t, x in zip(send, site):
        if t <= 0 or x > PIN:
            raise ValueError("invalid emission")
        pushes.setdefault(t, set()).add(x)
    high, result = set(), []
    for t in range(1, through+1):
        new = {x+1 for x in high if x < PIN}
        if hold and (t-1) % 442 and PIN in high:
            new.add(PIN)
        new.update(pushes.get(t, ()))
        if PIN in new and (not hold or t % 442 == 0):
            result.append(t)
        high = new
    return result


def direct(through, highs, backend="auto"):
    """Exact OR-gated lane with no hold, using a full cone."""
    highs = set(highs)
    if through < 0 or any(t < 1 for t in highs):
        raise ValueError("invalid gate interval")
    if backend == "python" or backend == "auto" and not EXE.is_file():
        return "python", observe(through, writes=[(t, PIN, 1) for t in sorted(highs)])
    left = PROBE-through
    events, writes = [], []
    for t in range(through+1):
        if t in highs:
            events.append((t, PIN-t-left, 0, 1))
            writes.append((t, PIN, 1))
        events.append((t, PROBE-t-left, 1))
    name, out = wired(cone(GROUND, left, PIN+through+1), events, backend)
    if len(out) != through+3:
        raise AssertionError("incomplete receiving cone")
    return name, Trace(out[2:], tuple(writes), ())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="000101")
    parser.add_argument("--moving", action="store_true")
    parser.add_argument("--incoming", type=int, nargs="*")
    parser.add_argument("--through", type=int, default=8000)
    args = parser.parse_args()
    if args.incoming is None:
        result = observe(args.through, writes=plan(args.bits, moving=args.moving))
    else:
        result = observe(args.through, incoming=args.incoming)
    print("writes", result.writes)
    print("first marker end", result.end, "first heartbeat mismatch", result.mismatch)
