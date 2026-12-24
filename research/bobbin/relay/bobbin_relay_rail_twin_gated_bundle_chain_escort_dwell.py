"""Five directions, one high pulse and one external reference.

The numerical geometry checks operate on the periodic program's phase
and exact integer coordinates. The native replay uses ordinary Rule 30
on a short delay bank. It never executes a whole CM2 program.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_flash import (
    GATE, View, data, film, plus, site, wall,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_launch import jump
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LANES = 2, 3, 6, 12, 18
PIN = View(0, 45410)
LEAVE = wall(21, -42)
LINE = wall(1, -1)
BACK = wall(1, -2)


def rates(d):
    if d < 1:
        raise ValueError("positive dimension required")
    t = 24000*d
    base = t*(d+1)
    return 42*base, 42*t*d, base+20


def marker(d, r, a, b):
    if not 0 <= r < d or not 2*d <= a < b < 64*d:
        raise ValueError("bad command")
    h, rem = divmod(42*d, a)
    if rem or h not in LANES:
        raise ValueError("unsupported multiplier")
    return h, h*b-42*r


def decode(d, f):
    """Decode the position within the western period for tests only."""
    _, _, stride = rates(d)
    t = 24000*d
    m, h = divmod(f%t, 20)
    label = (f-stride*m-h)//(42*t)
    return label%d, m, h


def lit(p):
    t, r = p
    return t, 408+t-r, 1


def spot(h):
    return View(370290*h, 543348*h+PIN.rays)


def listen(start, stride, read):
    """One fixed cadence and five staggered pins per group."""
    at = plus(start, jump(GATE, wall(stride, -40)))
    while True:
        for h in LANES:
            if read(lit(plus(at, spot(h)))) == "1":
                return h, plus(at, LEAVE)
        at = plus(at, wall(stride, -40))


def departure(h):
    if h not in LANES:
        raise ValueError("unrecognized lane")
    return wall(21-h, h)


def on_line(p):
    return p.time*LINE.rays == p.rays*LINE.time


def check(d, initial, j, a, b, skip=False):
    """Verify the geometry without iterating over enormous straight runs."""
    if not 0 < initial <= j:
        raise ValueError("bad argument")
    beta, c, stride = rates(d)
    q, r = divmod(j, d)
    n = a*q+b
    h, w = marker(d, r, a, b)
    base = stride-20
    at = beta*j-c*initial
    slot = at+stride*w
    if decode(d, (slot+h)%c) != (r, w, h):
        raise RuntimeError("marker failed")
    start = wall(slot, c*initial-40*w)
    reached = beta*j+(base-20)*w
    pos = plus(start, wall(reached, -2*reached))
    if not on_line(pos) or on_line(plus(pos, BACK)):
        raise RuntimeError("missed reference")
    if skip:
        extra = beta*h
        reached += extra
        pos = plus(pos, wall(extra, -2*extra))
        if on_line(pos):
            raise RuntimeError("missed the alternative return")
    step = departure(h)
    count = 2*base*n+(2*beta if skip else 0)
    landed = plus(plus(pos, View(count*step.time, count*step.rays)), GATE)
    target = n+(42-h if skip else 0)
    if landed != plus(wall(beta*target-c*initial, c*initial), GATE):
        raise RuntimeError("wrong successor")
    return reached, target, landed


def replay(backend="auto"):
    """A shortened wait of three frames, with a high on lane 6.
    The first arrival uses surplus zero. The following group has
    surplus 40. Both use the actual bank geometry and offsets.
    """
    stride = 3
    symbols = [0]*10
    symbols[-1] = 1
    row = Row(data(0), 408, film(3, symbols))
    cells = [site(GATE)]
    for h in LANES[:3]:
        t = 370290*(stride+h)-600
        cells.append((t, 408+t-543348*(stride+h)-45410, 1))
    name, values = sample(row, cells, backend)
    if values != ["01", "0", "0", "1"]:
        raise RuntimeError("wrong first split or delay result")
    pending = dict(zip(cells[1:], values[1:]))
    h, p = listen(GATE, stride, pending.pop)
    if h != 6 or p != wall(24, -82) or pending:
        raise RuntimeError("incorrect marker acquisition")
    return name, cells[-1][0], values, h


if __name__ == "__main__":
    print(replay())
