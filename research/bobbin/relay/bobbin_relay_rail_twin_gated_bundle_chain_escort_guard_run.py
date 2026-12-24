"""A signal at the moving physical front, with one external reference.

The native test evolves two independently loaded rows. It checks the
adjacent guard, including the opposite orientations for halt and proceed.
The route tests use synthetic input pulses to check the observer geometry.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_trigger import (
    View, ZERO, address, plus, record, tap, width,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_launch import jump
from research.general.orbits.orbits import sample

PAIR = View(31665, 22799)


def rates(d):
    beta = 2*d*d+2
    return beta, beta+2*d


def site(p):
    """Request far and near simultaneously. Strings returned by sample
    have to be reversed to display the near site first.
    """
    t, x, _ = tap(p)
    return t, x-1, 2


def wall(g, frames, debit):
    return View(15*((8229*g-1)*frames+debit), 181116*g*frames)


def run(d, r, a, b, read, origin=ZERO):
    """One hardwired channel. An inactive channel emits nothing."""
    g = width(d)
    beta, units = rates(d)
    if not (d >= 1 and d+2 <= a < b):
        raise ValueError("invalid command")
    t = 21796*address(d, r, a, b)
    start = plus(origin, View(t, t))
    if read(tap(start)) != "1":
        return None
    first = plus(origin, plus(wall(g, beta*b-units*r+1, units*r), PAIR))
    p = plus(start, jump(start, first))
    step = wall(g, beta*a-units*d, units*d)
    while True:
        feedback = read(site(p))[::-1]
        if feedback == "01":
            return p, None
        if feedback == "10":
            break
        if feedback != "11":
            raise ValueError("malformed contact")
        p = plus(p, step)

    # Return mode uses no command fields.
    line = wall(g, 1, -1)
    q = plus(p, jump(PAIR, wall(g, 2*d-1, -units)))
    step = wall(g, 2*d, -units)
    while q.time*line.rays != q.rays*line.time:
        q = plus(q, step)
    return p, q


def check(d, i, a, b, halt, previous=0):
    """Check one transition with prescribed samples and no decoded state in run."""
    g = width(d)
    beta, units = rates(d)
    k, r = divmod(i, d)
    n = a*k+b
    origin = wall(g, units*previous, -units*previous)
    t = 21796*address(d, r, a, b)
    cells = {tap(plus(origin, View(t, t))): "1"}
    for j in range(k+1):
        y = r+d*j
        frames = beta*(a*j+b)+1-units*y
        elapsed = 15*((8229*g-1)*frames+units*y)
        hit = plus(origin, View(elapsed+31665, 181116*g*frames+22799))
        cells[site(hit)] = "11" if j < k else ("10" if halt else "01")
    end = None if halt else wall(g, units*(previous+n-i), -units*(previous+n-i))
    if run(d, r, a, b, cells.pop, origin) != (hit, end) or cells:
        raise RuntimeError("incorrect path")
    return n, end


def replay(backend="auto"):
    """Read the same guard locations in two rows with different front sizes."""
    g, cards = 3, (1, 0, 1, 1)
    cells = {(0, 408, 1): "0", (0, 408-21796, 1): "1"}
    slots = []
    for f in (1, 3):
        for k in range(5):
            t = 15*((8229*g-1)*f+k)+31665
            request = t, 408+t-181116*g*f-22800, 2
            cells[request] = "11" if k < 4 else ("01" if f == 1 else "10")
            slots.append(request)
    for front in (4, 8):
        name, bits = sample(record(g, cards, front), list(cells), backend)
        raw = dict(zip(cells, bits))
        for p, expected in cells.items():
            if front == 8 and p[2] == 2:
                expected = "11"
            if raw[p] != expected:
                raise RuntimeError("wrong raw pair at "+str(p))
        yield name, front, slots[-1][0], [raw[p][::-1] for p in slots]


if __name__ == "__main__":
    for result in replay():
        print(result, flush=True)
