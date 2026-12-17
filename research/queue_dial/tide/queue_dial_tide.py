"""Reproduce Tide's transport table and replay the physical crossings.

The finite replay uses shortened Depth patches and representative rays.
Lean identifies the actual generated-head ray in the full installation.
"""
from research.compass_queue.flare.compass_queue_flare import bit
from research.copper.loom.copper_loom import base, stream
from research.general.orbits.orbits import first, sample
from research.queue_dial.depth.queue_dial_depth import short_row


def path():
    """Conservative pulse shapes with two arbitrary extra eastern bits."""
    words, width = {320}, 10
    result = []
    for t in range(118):
        phase = 47+39*t-t//2
        back = t % 2
        result.append((width, sorted(words)))
        if not back and bit(phase-1) == "0":
            if not all((w & 1) == int(bit(phase)) for w in words):
                raise AssertionError("western wall changed")
        west = int(bit(phase-2))+2*int(bit(phase-1))
        width_next = min(19, 10+(t+6)//6)
        extensions = ((w+(extra << width))*4+west for w in words for extra in range(4))
        words = {((x ^ (x >> 1 | x >> 2)) >> (1-back)) % (1 << width_next)
                 for x in extensions}
        width = width_next
    return result


def slots():
    """First certified high over a background zero on each moving ray."""
    shapes = path()[52:]
    result = []
    for residue in range(78):
        for t, (width, words) in enumerate(shapes):
            j = t+t//2-residue
            if 0 <= j < width and bit(47+39*t-t//2+j) == "0" and all(
                    (w >> j) & 1 for w in words):
                result.append(t)
                break
        else:
            raise AssertionError(("missed residue", residue))
    return result


def appointments(m, table):
    """Relative to the launch point at tick 33 of the delayed comparison."""
    t = 52*(m//78)+table[m % 78]
    s = t-28-118*(47+40*(t-28)-m-34) % 143
    if not (28 <= t-s <= 170 and (47+40*s-m) % 143 == 34):
        raise AssertionError("bad enable time")
    return (s, s-m), (t, t-m)


def replay(i, j, residues=range(78), backend="auto"):
    plan, row = short_row(stream(i, j))
    index = min(plan.left, plan.right)
    a, start, end = base(index), plan.delay+33, plan.delay+50+572*index
    table = slots()
    mode, event = first(row, "00", end+20, backend, site=2, vertical=True)
    if event != (end if i == j else None):
        raise AssertionError(("natural detector", i, j, event))
    count = 0
    for r in residues:
        (s, y), (t, z) = appointments(390+r, table)
        edit, crossing = (start+s, a+y), (start+t, a+z, 1)
        _, values = sample(row, [(*edit, 1), crossing], backend)
        if values != ["1", str(int(i == j))]:
            raise AssertionError(("crossing", r, values))
        _, edited = sample(row, [crossing], backend, flip=edit)
        if edited != [str(int(i != j))]:
            raise AssertionError(("edited crossing", r, edited))
        _, seen = first(row, "00", end+20, backend, site=2, vertical=True, flip=edit)
        if seen is not None:
            raise AssertionError(("veto", r, seen))
        count += 1
    return mode, event, count


if __name__ == "__main__":
    for operands in ((0, 0), (0, 1), (1, 0), (1, 1)):
        print(*operands, *replay(*operands))
