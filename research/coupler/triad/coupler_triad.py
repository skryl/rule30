"""Three inputs to one late site and a three-tick receiver at zero."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LEFT = "".join(bit(85-j) for j in range(143))
GUARDS = ("100010101010", "100010110001")
SITE = 20


def guard_masks():
    """Greatest closed family of stationary nine-site windows at phase 96."""
    previous = set(range(512))
    while True:
        phases = [previous]
        for j in range(10, -1, -1):
            west = int(bit(95+39*j))
            need = int(bit(96+39*j))
            candidates = set()
            for v in range(512):
                if not west and v % 2 != need:
                    continue
                y = ((2*v+west) ^ (v | (v >> 1))) % 512
                if y in phases[-1] and (v >= 256 or y ^ 256 in phases[-1]):
                    candidates.add(v)
            phases.append(candidates)
        if previous == phases[-1]:
            return [sum(1 << v for v in s) for s in phases[:0:-1]]
        previous = phases[-1]


def install(n, patch, right="0"):
    """The only spacers are copies of the left periodic medium."""
    if n < 1:
        raise ValueError("at least one link required")
    return Row(patch, SITE+143*n, LEFT, right)


def replay(n, patch, rounds, right="0", backend="auto"):
    """Check a finite run and return the first upper strobe, lower strobe and 010."""
    if rounds < 0:
        raise ValueError("negative horizon")
    row = install(n, patch, right)
    length = 11*(rounds+26*n)+2*SITE+15
    queries = [(t, 0, 1) for t in range(length)]
    for a, bound in ((SITE, rounds+26*n), (row.start, rounds)):
        for k in range(bound+1):
            queries.extend(((11*k, a, 3), (11*k+6, a-1, 1)))
    queries.sort()
    used, data = sample(row, queries, backend)
    observed = {(i, t): bits for (t, i, _), bits in zip(queries, data)}

    def high(a, bound):
        for k in range(bound+1):
            changed = observed[a, 11*k] != "001"
            if changed != (observed[a-1, 11*k+6] == "1"):
                raise AssertionError(("compression", a, k))
            if changed:
                return k
        return None

    upper = high(row.start, rounds)
    lower = high(SITE, rounds+26*n)
    if lower != (None if upper is None else upper+26*n):
        raise AssertionError(("relay", upper, lower))
    col = "".join(observed[0, t] for t in range(length))
    end = col.find("010")
    if lower is None:
        if end != -1:
            raise AssertionError(("premature", end))
        return used, None, None, None
    if observed[SITE, 11*lower] != "000":
        raise AssertionError("missing normalized trigger")
    if end+2 != 11*lower+2*SITE+4:
        raise AssertionError(("timing", lower, end))
    # Separate one-cell diagnostic, applied after sampling the indicated tick.
    ticks = [(t, 0, 1) for t in range(end+13)]
    _, edits = sample(row, ticks, backend, flip=(11*lower, SITE+2))
    if "010" in "".join(edits):
        raise AssertionError("veto failed")
    return used, upper, lower, end+2
