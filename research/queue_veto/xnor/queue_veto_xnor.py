"""A stationary Vane controller computes equality of two literal inputs.

For the selected nonerasing eight-rule family, eventual singleton is
equivalent to equality. The receiver predicts that outcome from two
digits. It does not collect commands generated later by a moving queue.
"""

from argparse import ArgumentParser
from itertools import product

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import PROBES, SITE, pattern
from research.track_chime.vane.track_chime_vane import PAYLOAD, SLOT, START, encode, length, sweep, west
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack
from research.track_chime.octet import track_chime_octet as gate


POS = (972, 3300)
PINS = (1038, 3366)
HEADER = 63


def total(m):
    """Read the five decimations from shortest to longest."""
    if m < 0:
        raise ValueError("expected a nonnegative family index")
    n = length(3*m+2)
    for scale in (4, 4, 8, 4, 8):
        n = scale * (n-6) + scale//4
    return n


def digits(a, b, m=0):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    i, j = POS
    return "0"*i + str(int(a)) + "0"*(j-i-1) + str(int(b)) + "0"*(total(m)-j-1)


def journey(a, b, m=0):
    """Run the uncompressed two-phase source until singleton or repetition."""
    seen = set()
    p, bits = 0, digits(a, b, m)
    while (p, bits) not in seen:
        yield p, bits
        if len(bits) == 1:
            return
        seen.add((p, bits))
        p, bits = sweep(p, bits)


def east(a, b, m=0):
    """Load the actual Uniform source at 63. No copy of either digit."""
    panel = word(PHASES[5], WIDTHS[5]) + word(93290743660 % (1 << 34), 34)
    source = initial(latch(PAYLOAD), pack(digits(a, b, m))).data
    if len(panel) != HEADER or not source.startswith("101"):
        raise AssertionError("alignment")
    return panel + source


def replay(a, b, m=0, *, diagnostic=False, full=False, backend="auto"):
    """Check the ordinary raw orbit, or a separate single-cell diagnostic."""
    data = east(a, b, m)
    control = west(backend) if full else gate.issue("", backend)
    row = Row(control + data, -len(control))
    change = (gate.ARRIVAL, 278) if diagnostic else None
    # Sample the contact before any diagnostic change.
    expected = {(0, j, 1): str(int(x)) for j, x in zip(PINS, (a, b))}
    expected[gate.ARRIVAL, gate.PORT, 5] = "01101" if a == b else "01011"
    stored = (a == b) ^ diagnostic
    branch = gate.HIGH if stored else gate.LOW
    expected[gate.PERIOD, 0, WIDTHS[branch]] = word(PHASES[branch], WIDTHS[branch])
    probes = tuple(range(7)) + PROBES
    if full:
        for k in (1, 2):
            label = encode(2, bool(k % 2), 3 if stored else 0)
            expected[k*SLOT, 0, WIDTHS[label]] = word(PHASES[label], WIDTHS[label])
    points = list(expected)
    if full:
        points.extend((k*SLOT + START + j, SITE, 1) for k in range(3) for j in probes)
    points.sort()
    engine, values = sample(row, points, backend, flip=change)
    actual = dict(zip(points, values, strict=True))
    for point, value in expected.items():
        if actual[point] != value:
            raise AssertionError((point, actual[point], value))
    alarms = tuple(k*SLOT + START for k in range(3 if full else 0)
                   if all(actual[k*SLOT + START + j, SITE, 1] == pattern()[j] for j in probes))
    if alarms != ((2*SLOT + START,) if full and stored else ()):
        raise AssertionError(("alarm windows", alarms))
    return engine, actual[gate.ARRIVAL, gate.PORT, 5], branch, alarms


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="check the next two complete returns")
    args = parser.parse_args()
    for u, v in product((0, 1), repeat=2):
        route = list(journey(u, v))
        print("inputs", u, v, "source lengths", [len(w) for _, w in route], flush=True)
        print("ordinary", replay(u, v, full=args.full), flush=True)
        print("diagnostic", replay(u, v, diagnostic=True), flush=True)
