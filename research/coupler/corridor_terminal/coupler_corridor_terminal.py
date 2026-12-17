"""The conditional one-pin receiver on the growing Flare corridor."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_dispatch.compass_queue_flare_dispatch import PULSE
from research.compass_queue.flare_focus.compass_queue_flare_focus import _inverse
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_resend_rise.compass_queue_flare_resend_rise import SHIELD
from research.compass.tally.compass_tally import evolve
from research.coupler.corridor.coupler_corridor import PROFILE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def board(depth, suffix):
    suffix = binary(suffix)
    if depth < 1:
        raise ValueError("positive depth required")
    t, a = 33*depth+2, 286*depth+64
    width = a+24-t-9
    prefix = "".join(bit(37+i+24) for i in range(-width, -24))
    z = int((prefix+f"{PROFILE:017b}"[::-1]+"0110000")[::-1], 2)
    y = int(suffix[::-1] or "0", 2)
    history = []
    for _ in range(t):
        history.append(y & 3)
        y = evolve(y, 1)
    for v in reversed(history):
        z = _inverse(z, width, v)
    return Row(f"{z:0{width}b}"[::-1]+suffix, 9, LEFT)


@dataclass(frozen=True)
class Reading:
    depth: int
    tick: int
    site: int
    initial: int
    delivered: int
    modified: bool
    first_change: int | None
    through: int
    backend: str


def replay(depth, suffix, flip=False, backend="auto"):
    x = board(depth, suffix)
    t, a = 33*depth+2, 286*depth+64
    pin, alarm = a+24, 605*depth+171
    z = evolve(int(suffix[::-1] or "0", 2), t)
    if z & 30:
        raise ValueError("payload needs a four-zero guard at delivery")
    high = (z & 1) ^ int(flip)
    key = (t, a, 29)
    settle = (t+4, a-3, 9)
    shield = (t+20, a+20, 9)
    visits = [(t+i, a+6, 2) for i in (13, 24, 35)]
    column = [(i, 2, 1) for i in range(alarm+100)]
    probes = sorted([key, settle, shield]+visits+column)
    mode, raw = sample(x, probes, backend, flip=(t, pin) if flip else None)
    out = dict(zip(probes, raw, strict=True))
    expected = PROFILE+((6+128*(z & 1)) << 17)
    if int(out[key][::-1], 2) != expected:
        raise AssertionError("lost profile")
    if high:
        if int(out[shield][::-1], 2) not in SHIELD:
            raise AssertionError("missing shield")
    elif out[settle] != "000111100" or [out[p] for p in visits] != ["11", "11", "00"]:
        raise AssertionError("wrong entrance or gate visits")
    actual = next((i for i, p in enumerate(column) if out[p] != PULSE[i % 11]), None)
    if actual != (None if high else alarm):
        raise AssertionError(("clock", actual))
    return Reading(depth, t, pin, int(suffix[:1] or "0"), z & 1, flip, actual, alarm+99, mode)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int, nargs="?", default=3)
    parser.add_argument("suffix", nargs="?", default="1")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for diagnostic in (False, True):
        print(replay(args.depth, args.suffix, diagnostic, args.backend))
