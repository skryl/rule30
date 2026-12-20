"""Route one chosen recurrent high result to site zero on the same Rule 30 orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit.grid_revisit_visit_dispatch import WHICH, prefix
from research.general.lamp_stop.meter_beacon import CLOCK, WORDS, listen
from research.general.lamp_stop.meter_live import CHARGE, RESET, XOR, field, picture
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse


@dataclass(frozen=True)
class Layout:
    tick: int
    pin: int
    offset: int
    wire: int
    stop: int


def layout(j):
    """All dimensions depend on the designated visit j only."""
    if j < 0:
        raise ValueError("negative visit")
    tick = visit.time(j) + 23
    wire = 2*(tick+4)
    pin = 868 + 20*wire + 5
    stop = 52 + 30*(47+wire)
    return Layout(tick, pin, pin-tick+35, wire, stop)


def stock(a):
    """Use the dispatch's eastern period, keeping exactly through ray 35."""
    if a < 0:
        raise ValueError("negative dispatch index")
    return Row(prefix(0, a).data[:-16], -35, "0", visit.BEAT[::-1])


@lru_cache(maxsize=4)
def _receiver(stop):
    drive = "".join(str(picture(t-stop, t)+2*picture(t-stop+1, t))
                    for t in range(stop))
    stripe = _inverse("10", stop, drive)
    wallpaper = "".join(str(picture(j, 0)) for j in range(-stop, 21))
    return stripe + wallpaper


def dock(j, accept):
    """Receiver at the chosen tick, independent of the eastern input."""
    if accept not in (0, 1):
        raise ValueError("expect a single polarity bit")
    g = layout(j)
    path = "00" + XOR[1-accept] + CHARGE[1] + RESET + "1"*g.wire
    target = _receiver(g.stop) + field(path)[::-1]
    return _inverse(target, 4, "3030") + "11100000"


def install(a, j, accept=1, *, backend="auto"):
    """Prewind only against the two eastern cells strictly before the event.

    This is a scheduled receiver. Its initial western part depends on a and j.
    No observation or replacement happens during the actual orbit.
    """
    g = layout(j)
    row = stock(a)
    _, pairs = sample(row, ((t, t-35, 2) for t in range(g.tick)), backend)
    drive = "".join(str(int(p[::-1], 2)) for p in pairs)
    west = _inverse(dock(j, accept), g.tick, drive)
    start = -4*(g.stop+4+g.tick)-2
    if start + len(west) != g.pin - g.tick:
        raise AssertionError("bad bridge alignment")
    return Row(west+row.data, start, "01", row.right)


@dataclass(frozen=True)
class Readout:
    operand: int
    computed: int
    detected: int | None
    rereads: tuple[int, int] | None
    next_high: int | None


def replay(a, j, accept=1, *, flip=False, reuse=True, backend="auto"):
    """Check every detector window and, optionally, the next two high reads."""
    k, phase = divmod(a+17+j, 8192)
    if phase != WHICH[0]:
        raise ValueError("require (a+17+j)%8192 = 2375")
    row = install(a, j, accept, backend=backend)
    g = layout(j)
    t, pin = g.tick, g.pin
    edit = (t, pin) if flip else None
    limit = t+4+g.stop
    name, _, trace = listen(row, limit+128, backend=backend, flip=edit)
    end = trace.find(WORDS[1])
    hit = None if end < 0 else end+7
    queries = [(t-3, pin-1, 1), (t-2, pin-2, 1), (t, pin-8, 9)]
    if reuse:
        for i, r in ((6089, 21), (8192, 21), (8192, 23)):
            u = visit.time(j+i)+r
            queries.append((u, u-35+g.offset, 1))
    _, (lo, hi, adapter, *later) = sample(row, queries, backend, flip=edit)
    operand = int(hi+lo, 2)
    high = int(adapter[-1])
    if adapter[:-1] != "11100000" or operand != k % 4 or high != int(hi) ^ int(lo):
        raise AssertionError((adapter, operand, k % 4))
    value = high ^ flip
    if hit != (limit if value == accept else None):
        raise AssertionError((hit, limit, value, accept))
    if any(c != CLOCK[(u-t-4) % 30] for u, c in enumerate(trace[:limit])):
        raise AssertionError("unexpected prehistory")
    if hit is None and "0" in trace[limit:]:
        raise AssertionError("site zero failed to lock high")
    reads, update = None, None
    if reuse:
        x, y, update = map(int, later)
        reads = (x, y)
        if reads != (value, value) or update != (value ^ ((k+1) % 2)):
            raise AssertionError((reads, update, value, k))
    return name, Readout(operand, high, hit, reads, update)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("a", type=int, help="eastern dispatch parameter")
    p.add_argument("j", type=int, help="chosen increment visit")
    p.add_argument("--accept", type=int, choices=(0, 1), default=1)
    p.add_argument("--flip", action="store_true", help="diagnostic flip at the high result")
    p.add_argument("--quick", action="store_true", help="omit the later high reads")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    print(layout(a.j))
    print(*replay(a.a, a.j, a.accept, flip=a.flip, reuse=not a.quick, backend=a.backend))


if __name__ == "__main__":
    main()
