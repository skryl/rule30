"""Find a periodic left-moving signal and a persistent NAND output."""
from itertools import product
import json

from research.general.rule30.rule30 import Row, binary


BACKGROUND = "0111111001001101101000110000"
INPUTS = tuple(product((0, 1), repeat=2))


def gate(a, b, right="0"):
    """Prepare two independent sites on the carrier. The right tail is free."""
    bits = binary(str(a)+str(b))
    if len(bits) != 2:
        raise ValueError("expected two input bits")
    return Row(BACKGROUND[0]+bits[0]+BACKGROUND[2:8]+bits[1], 0, BACKGROUND[::-1], right)


def ring(period, previous):
    """Reconstruct leftwards from (previous, zero) on a periodic time axis.

    Each trace packs tick t in bit t. The two later columns determine
    their predecessor. A repeated pair closes the ring only if it is
    the original pair.
    """
    if period <= 0 or not 0 <= previous < 1 << period:
        raise ValueError("invalid period or trace")
    y, z = previous, 0
    seen, traces = set(), []
    while (y, z) not in seen:
        seen.add((y, z))
        traces.append(z)
        y, z = ((z >> 1) | ((z & 1) << (period-1))) ^ (y | z), y
    if (y, z) == (previous, 0):
        return [traces[0], *reversed(traces[1:])]


def trial(period, traces):
    """Vary the first sites after two consecutive zero diagonals.

    Evolve the four short packed rows until their entire common state
    repeats at the same phase. Test for an AND followed by a recurring
    NAND at the second input's moving coordinate.
    """
    if 0 not in traces[1:]:
        return
    j = traces.index(0, 1)+1
    middle = sum((traces[i] & 1) << (i-1) for i in range(2, j))
    rows = tuple(middle | a | (b << (j-1)) for a, b in INPUTS)
    output, seen = [], {}
    while (len(output) % period, rows) not in seen:
        phase = len(output) % period
        seen[phase, rows] = len(output)
        output.append(tuple(r >> (j-1) for r in rows))
        edge = (traces[-1] >> phase) & 1  # site -1, with site 0 low
        rows = tuple((((r << 2) | edge) ^ ((r << 1) | r)) & ((1 << j)-1) for r in rows)
    start = seen[len(output) % period, rows]
    if len(output)-start != period:
        return
    target = tuple(a & b for a, b in INPUTS)
    for t, values in enumerate(output):
        if values != target:
            continue
        for u in range(t+1, len(output)):
            if u == j-1 and all(o == tuple(1-v for v in target) for o in output[u::period]):
                return dict(background="".join(str(x & 1) for x in traces), period=period,
                            inputs=[1, j], and_tick=t, nand_tick=u, repeat=[start, len(output)])


def discover():
    """Search all nonzero predecessor traces with temporal period 1 to 4."""
    results = []
    for period in range(1, 5):
        for previous in range(1, 1 << period):
            traces = ring(period, previous)
            if traces and (result := trial(period, traces)):
                results.append(result)
    # Read the first NAND at the original first input site. Break ties
    # in favor of a long run of fixed ones between the two input cells.
    return min(results, key=lambda r: (r["inputs"][1], -r["background"][2:8].count("1")))


if __name__ == "__main__":
    print(json.dumps(discover(), separators=(",", ":")))
