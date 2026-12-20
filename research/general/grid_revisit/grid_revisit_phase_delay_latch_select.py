"""A selected literal bit switches a period-34 arrival by 3060 ticks."""

from functools import cache

from research.general.grid_revisit.grid_revisit_phase_delay_latch import west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_pair import slot
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge_proof import layers
from research.hidden_tile.follow.hidden_tile_follow_phase import effective, pair, tick


def probe(k):
    return 945+7020*k


def _prepare(template):
    n = len(template)
    z = int((template+slot(0, 0)[:4])[::-1], 2)
    return f"{tick(tick(z)):0{n+4}b}"[::-1][:n]


@cache
def _block(q):
    return _prepare(slot(0, q)+slot(0, 0)*8+slot(1, q)+slot(0, 0)*8)


def east():
    """Fixed right period shared by all finite inputs."""
    return _block(0)


def source(q, w):
    """Return the compiled converter and memory, excluding the right period."""
    if len(binary(q)) != len(binary(w)):
        raise ValueError("one literal bit per record required")
    header = _prepare(f"{layers()[17]:0764b}"[::-1])
    data = list(header+"".join(_block(int(b)) for b in q))
    for k, b in enumerate(w):
        data[probe(k)] = b
    return "".join(data)


def install(q, w):
    return Row(source(q, w), 0, west(), east())


def replay(q, w, *, backend="auto"):
    """Scan the effective phase-34 clock at the converter's moving boundary."""
    x = install(q, w)
    through = 742+3060*max(0, 2*len(q)-1)
    engine, values = sample(x, [(t, t, 2) for t in range(through+1)], backend)
    for t, bits in enumerate(values):
        if effective(int(bits[::-1], 2)) != pair(24+t):
            _, (word,) = sample(x, [(t, t, 20)], engine)
            return engine, t, word
    return engine, None, None
