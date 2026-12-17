"""Ordinary Rule 30 builds a family of Flare entrances past an initial defect."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_focus.compass_queue_flare_focus import _inverse
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_resend_rise.compass_queue_flare_resend_rise import neutral
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


PROFILE = 47825


def grow(depth, payload):
    """Retain an arbitrary moving input behind the non-opening profile."""
    payload = binary(payload)
    if depth < 1:
        raise ValueError("positive corridor depth required")
    t, edge = 33*depth+2, 286*depth+64
    width = edge+17-t-9
    target = "".join(bit(37+i+17) for i in range(-width, -17))+f"{PROFILE:017b}"[::-1]
    x = int(payload[::-1] or "0", 2)
    saved = []
    for _ in range(t):
        saved.append(x & 3)
        x = evolve(x, 1)
    y = int(target[::-1], 2)
    for pin in reversed(saved):
        y = _inverse(y, width, pin)
    return Row(f"{y:0{width}b}"[::-1]+payload, 9, LEFT)


@dataclass(frozen=True)
class Reading:
    depth: int
    defect: int
    fresh: int
    landings: int
    last: int
    backend: str


def replay(depth, payload, backend="auto"):
    x = grow(depth, payload)
    defect = next(9+i for i, b in enumerate(x.data) if b != bit(47+i))
    if defect not in (43, 51):
        raise AssertionError(("first departure", defect))
    t, edge = 33*depth+2, 286*depth+64
    splice = edge+17-t
    start = (t, edge, 17)
    upper = [(j, splice+j, len(payload)) for j in range(t+1)] if payload else []
    landings = [(29*k+11*i, 9+13*k, 9) for k in range(5*depth+1) for i in range(k+1)]
    visits = {(s+11*i+9, a, 19) for s, a, _ in landings for i in range(7)}
    probes = sorted(set([start]+landings+upper) | visits)
    mode, samples = sample(x, probes, backend)
    out = dict(zip(probes, samples, strict=True))
    if out[start] != f"{PROFILE:017b}"[::-1]:
        raise AssertionError("lost profile")
    ray = int(payload[::-1] or "0", 2)
    for q in upper:
        if ray != int(out[q][::-1], 2):
            raise AssertionError(("changed upper ray", q))
        ray = evolve(ray, 1)
    for q in landings:
        if out[q] != "000111100":
            raise AssertionError(("missing fresh entrance", q))
    for q in visits:
        if not neutral(int(out[q][::-1], 2)):
            raise AssertionError(("premature opening or protection", q))
    return Reading(depth, defect, 5*depth-3, len(landings), 200*depth+75, mode)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int, nargs="?", default=4)
    parser.add_argument("payload", nargs="?", default="01000001000")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.depth, args.payload, args.backend))
