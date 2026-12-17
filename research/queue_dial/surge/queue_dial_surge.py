"""Find sensitive crossings and replay the resulting single changes.

Dates and positions in the replay use shortened Depth patches. The
generated rank and the full comparison delay are proved in Lean.
"""
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.copper.loom.copper_loom import base, stream
from research.general.orbits.orbits import first, sample
from research.queue_dial.depth.queue_dial_depth import short_row


def wall(p, n):
    return sum(int(bit(p+i)) << i for i in range(n))


def path():
    words, width = {320}, 10
    result = []
    for t in range(118):
        p = 47+39*t-t//2
        result.append((width, sorted(words)))
        if t % 2 == 0 and bit(p-1) == "0":
            if not all((w & 1) == int(bit(p)) for w in words):
                raise AssertionError("western wall changed")
        width_next = min(22, 11+t//5)
        west = wall(p-2, 2)
        extended = ((w+(extra << width))*4+west for w in words for extra in range(4))
        words = {((x ^ (x >> 1 | x >> 2)) >> (1-t % 2)) % (1 << width_next)
                 for x in extended}
        width = width_next
    return result


@lru_cache(None)
def launch(p):
    """A single change in the bare wall. Retain the first standard pulse."""
    x = wall(p-90, 140) ^ (1 << 90)
    for lag in range(46):
        offset = (p+39*lag-47) % 143
        if offset <= 23:
            n = 90-lag-offset
            if (n+10+2*lag <= 140 and x >> n & 1023 in (320, 800, 544)
                    and x % (1 << n) == wall(p-90+40*lag, n)):
                return lag, offset
        x ^= x >> 1 | x >> 2
    return None


def visits():
    """Prefer a sensitive high that gives the earliest stationary report."""
    best = {}
    for t, (width, words) in enumerate(path()):
        for j in range(width):
            m = t+t//2-j
            p = (47+40*t-m) % 143
            if 78 <= m < 156 and bit(p) == "0" and all((w >> j) & 1 for w in words):
                match = launch(p)
                if match is None:
                    continue
                lag, offset = match
                shift, remainder = divmod(3*t+lag-2*(m+offset), 11)
                if remainder or not 0 <= shift:
                    raise AssertionError("inconsistent clock")
                if m not in best or shift < best[m][-1]:
                    best[m] = t, lag, offset, shift
    return [best[m] for m in range(78, 156)]


def crossing(m, table):
    t, lag, offset, shift = table[m % 78]
    t += 52*(m//78-1)
    if 3*t+lag != 2*(m+offset)+11*shift:
        raise AssertionError("bad transport")
    return t, t-m, 11*shift


def replay(i, j, residues=range(78), backend="auto"):
    plan, row = short_row(stream(i, j))
    k = min(plan.left, plan.right)
    a, start, end = base(k), plan.delay+33, plan.delay+50+572*k
    table = visits()
    mode, event = first(row, "00", end+50, backend, site=2, vertical=True)
    if event != (end if i == j else None):
        raise AssertionError(("natural detector", i, j, event))
    count, probes = 0, 0
    for m in [200, 278, 356]+[390+r for r in residues]:
        t, z, shift = crossing(m, table)
        point = start+t, a+z
        _, values = sample(row, [(*point, 1)], backend)
        if values != [str(int(i == j))]:
            raise AssertionError(("crossing", m, values))
        probes += 1
        if i == j and m % 78 != 44:
            continue
        _, hit = first(row, "00", end+50, backend, site=2, vertical=True, flip=point)
        if hit != (None if i == j else end+shift):
            raise AssertionError(("edited alarm", m, hit, end+shift))
        count += 1
    return mode, event, probes, count


if __name__ == "__main__":
    for operands in ((0, 0), (0, 1), (1, 0), (1, 1)):
        print(*operands, *replay(*operands))
