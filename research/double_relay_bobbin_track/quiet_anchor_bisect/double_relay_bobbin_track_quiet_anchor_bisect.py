"""Width-only two-bisection calibration for a common nonlinear aperture.

The search works with an oracle of complete Boolean cubes. The reduced
fixture uses actual Rule 30 rays with short ranks. Literal tag evolution
is checked independently with the full seven-bit cell alphabet.
"""
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import number
from research.double_relay_bobbin_track.quiet_anchor_axis.double_relay_bobbin_track_quiet_anchor_axis import put, words
from research.double_relay_bobbin_track.quiet_anchor_square.double_relay_bobbin_track_quiet_anchor_square import Gate, TWO, branch
from research.double_relay_bobbin_track.quiet_anchor_station.double_relay_bobbin_track_quiet_anchor_station import Install, replay
from research.general.orbits.orbits import sample
from research.track.beacon.track_beacon import distance, walk
from research.watch.ray.watch_ray import Reader, FINISH, hop, key


class Plan(NamedTuple):
    phase: int
    gate: Gate
    labels: tuple
    probes: tuple
    limit: int


def room(r):
    if r < 0:
        raise ValueError("negative free width")
    return 8+r+2*((r+4).bit_length()-1)


def bisect(test, bits):
    """An adjacent 0 to 1 transition. Only the endpoint values matter."""
    point = 0
    for j in reversed(range(bits)):
        mid = point+(1 << j)
        if not test(mid):
            point = mid
    return point


def choose(m, p, d, f):
    """Return a Plan for a clock with flip period p and second step d."""
    if m < 2 or d <= 0 or p < 2*d or d & (d-1) or p & (p-1):
        raise ValueError("need at least two fields, powers of two and p >= 2d")
    q, r = (p//(2*d)).bit_length()-1, p.bit_length()-1
    domain = words(m)
    suffixes = words(m-1)
    labels = words(m-2)
    probes = []

    @lru_cache(maxsize=None)
    def cube(i):
        probes.append(i)
        colors = {w: f(i, w) for w in domain}
        if any(v not in (0, 1) for v in colors.values()):
            raise ValueError("expected Boolean colors")
        return colors

    @lru_cache(maxsize=None)
    def info(i):
        c = cube(i)
        counts = [sum(c[put(w, j, 1)] ^ c[put(w, j, 0)] for w in suffixes)
                  for j in range(1, m)]
        narrow = all(4*(m-1)*min(z, len(suffixes)-z) < len(suffixes) for z in counts)
        return narrow, tuple(len(suffixes) <= 2*z for z in counts)

    slopes = info(0)[1]

    def verify(i):
        narrow, bits = info(i)
        return narrow and bits == slopes

    def signal(i):
        c = cube(i)
        mass = 0
        for w in suffixes:
            lin = sum(v for x, v in zip(w, slopes) if x == "1") & 1
            mass += c["0"+w] ^ lin
        return 2*mass >= len(suffixes)

    if verify(0):
        base = signal(0)
        j = 2*d*bisect(lambda t: signal(2*d*t) != base, q)
        u = j if not verify(j) else (j+d if not verify(j+d) else j+2*d)
        where = 1+bisect(lambda i: not verify(min(i, u)), r)
    else:
        where = 0

    for i in (where, where+p):
        c = cube(i)
        for j, k in product(range(m-1), repeat=2):
            squares = {a: [] for a in TWO}
            g = Gate(j, k, 0, 0)
            for w in labels:
                lows = [a for a in TWO if not c[g.vector(w, *a)]]
                if len(lows) == 1:
                    squares[lows[0]].append(w)
            for (a, b), good in squares.items():
                if 32*(m-1)**2*len(good) >= 1 << (m-1):
                    if len(probes) > q+r+5:
                        raise AssertionError("exceeded the query bound")
                    return Plan(i, Gate(j, k, a, b), tuple(good), tuple(probes), q+r+5)
    raise ValueError("failed clock assumptions")


def reduced(m=7, rank=7, start=0):
    """Use single-bit age digits for a small physical replay."""
    if not 2 <= m <= rank or not 3 <= rank <= 10 or start < 0:
        raise ValueError("need 2 <= m <= rank, 3 <= rank <= 10 and start >= 0")
    d = distance(rank)
    period = 2 << rank
    taps = []
    state = 3
    for _ in range(period):
        taps.append((state >> d) & 1)
        state = walk(state, 1)

    def f(i, v):
        return taps[(4+2*number(v)+2*(i+start)) % period]

    plan = choose(m, 1 << (rank-1), 2, f)
    t = 2*period+1+2*plan.phase
    for w, (x, y) in product(plan.labels, TWO):
        v = plan.gate.vector(w, x, y)
        row = walk(3, 3+2*(number(v)+start))
        initial = sum(((row >> j) & 1) << (d-j) for j in range(d+1))
        state, path = initial, []
        for _ in range(t):
            path.append(key(state))
            state = hop(state)
        reader = Reader(0, (0,), initial, 0, tuple(path), 0, (), FINISH, "")
        yield plan, w, x, y, Install(rank-2, (), t-(1 << rank), reader)


def physical(m=7, rank=7, start=0, backend="auto"):
    """Check raw recurrence, single flips and two-flip repair on the orbit."""
    seen = set()
    common = None
    period = 2 << rank
    for plan, w, x, y, install in reduced(m, rank, start):
        if install.reader.initial in seen:
            raise AssertionError("lost input")
        seen.add(install.reader.initial)
        record = replay(install, backend)
        p, j, pulse = record.report
        t, s, val = record.capture
        if val != bool(plan.gate.weight(x, y)) or pulse == val:
            raise AssertionError("wrong capture")
        row = install.cone()
        _, (west,) = sample(row, [(t, -64, s+64)], backend)
        if common is not None and common != (t, s, west):
            raise AssertionError("west changed")
        common = t, s, west
        u = p-period
        first = u, j-period
        second = p, j
        windows = [(k, s-t+k, 32) for k in (u, p, t, p+period, t+period)]
        _, (a, b, c, e, z) = sample(row, windows, backend)
        if a != b or b != e or c != z or a[0] != str(pulse) or c[0] != str(val):
            raise AssertionError("wrong raw recurrence")
        for edit in (first, second):
            _, after = sample(row, windows[2:], backend, flip=edit)
            for old, new in zip((c, e, z), after):
                if old[0] == new[0] or old[1:] != new[1:]:
                    raise AssertionError("lost ray flip")
        _, repaired = sample(row, windows[2:], backend, flips=(first, second))
        if repaired != [c, e, z]:
            raise AssertionError("repair failed")
        yield plan, w, x, y, record


if __name__ == "__main__":
    print("Two long bisections with a synthetic affine starting cube")
    m, p, d = 5, 1 << 329, 1 << 56
    plan = choose(m, p, d, lambda i, v: ((i+int(v[0])+d*number(v[1:]))//p) & 1)
    print(len(plan.probes), "distinct phases of at most", plan.limit, plan.gate, plan.labels)
    print("Literal tag program")
    for x, y in TWO:
        record = branch(Gate(0, 1, 1, 0), "0110", x, y)
        print(x, y, record.k, repr(record.generated), record.appendant)
    print("Separate reduced-rank Rule 30 aperture")
    for result in physical(3, 6, 22):
        print(result)
