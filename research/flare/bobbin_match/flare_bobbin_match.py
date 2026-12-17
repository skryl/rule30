"""A two-packet Rule 30 equality test for independent Bobbin depth words.

Each marker depends on only one operand. Neither the source nor the
expected alarm time is evaluated when constructing the board.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_resend_rise.compass_queue_flare_resend_rise import SHIELD
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import blocks, literal, tree
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PLAIN = 0x1CDCCA43CBE710B5BCB4841F4627477BE478
PERIOD = f"{PLAIN:0143b}"[::-1]
L_PINS = (14,)
R_PINS = (11, 12, 18, 23)


def tape(i, j):
    return blocks(tree(2*i))+"00000"+blocks(tree(2*j))


def lengths(w):
    """Count complete groups on each side of the first blank group."""
    if set(w)-{"0", "1"}:
        raise ValueError("expected binary input")
    for k in range(len(w)//5):
        if w[5*k:5*k+5] == "00000":
            return k, len(w)//5-k-1
    return len(w)//5, 0


def install(w):
    left, right = lengths(w)
    stripes = list(PERIOD*(left+right+1))
    for slot, pins in ((left, L_PINS), (right, R_PINS)):
        for offset in pins:
            k = 143*slot+offset
            stripes[k] = "0" if stripes[k] == "1" else "1"
    return Row("".join(stripes)+w, 9, LEFT)


def certificate(w, bound):
    """Independent check on raw source sweeps. Only used by the verifier."""
    for t, raw, (q, fifo) in literal(w, bound):
        if not raw:
            return "empty", t
        if q == 4 and fifo and 3 not in fifo:
            return "permanent", t
    raise AssertionError("insufficient sweeps")


@dataclass(frozen=True)
class Reading:
    groups: tuple
    source: str
    source_command: int
    receiver: int
    packets_through_97: tuple
    shield_at_9: bool
    first_00_end: int | None
    spatial: int | None
    through: int
    backend: str


def replay(i, j, *, backend="auto"):
    w = tape(i, j)
    x = install(w)
    groups = lengths(w)
    k = min(groups)
    a = 9+143*k
    end = 128+286*k
    windows = [(t, -2, 5) for t in range(end+1)]
    windows.extend((t, a-6, 25) for t in range(98))
    windows.sort()
    name, raw = sample(x, windows, backend)
    west, local = raw[:196:2]+raw[196:], raw[1:196:2]
    trace = "".join(bits[4] for bits in west)
    first = first_end(trace, "00")
    spatial = next((t for t, r in enumerate(west) if r[:4] == "0011"), None)
    if first != first_break(trace):
        raise AssertionError("heartbeat")
    shield = int(local[9][6:][::-1], 2)
    sealed = shield % 1024 == 0x25A and (shield >> 10) in SHIELD
    packets = tuple(t+1 for t in range(97) if local[t][14:20] == "111101")
    if any(local[t][15:19] != "0000" for t in packets):
        raise AssertionError("packet")
    catches = [t for t, r in enumerate(local) if all(r[b] == "0" for b in (0, 3, 15, 16))]
    outcome, at = certificate(w, 2*min(i, j)+4)
    if outcome == "empty":
        if sealed or packets != (62, 97) or catches != [97]:
            raise AssertionError(("retry", packets, catches))
        if (first, spatial) != (end-1, end):
            raise AssertionError(("flight", first, spatial))
    elif not sealed or first is not None or spatial is not None or catches:
        raise AssertionError(("quiet", first, spatial))
    return Reading(groups, outcome, at, a, packets, sealed, first, spatial, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("i", type=int)
    p.add_argument("j", type=int)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    print(replay(args.i, args.j, backend=args.backend))
