"""Raise a single Apex sensor sample and follow it to a fresh empty return."""

from argparse import ArgumentParser

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import stock, step
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import SITE, detect
from research.tag_relay_apex.tag.tag_relay_apex_tag import MESSAGES, PERIOD, issue
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance

BURST = 0x5FD007FC15F9


def certificate():
    """Recreate the six-bit suffix proof for the 47-tick carrier launch."""
    width, mask, path, burst = 101, (1 << 64)-1, 0, 0
    z = stock(95-1786+11*1543, width) ^ (1 << 94)
    for t in range(47):
        if width <= 94-t:
            raise AssertionError(("lost sensor", t))
        burst |= ((z >> (94-t)) & 1) << t
        keep, mask = advance(mask, z >> (width-2) & 3)
        width += keep-2
        path |= (keep + 8*mask) << (67*t)
        z = step(z)
    carrier = stock(95-1786+11*1590, 52) ^ (1 << 50)
    if width < 52 or z & ((1 << 52)-1) != carrier or burst != BURST:
        raise AssertionError("wrong carrier or startup")
    return path


def replay(i, visit=2, *, right="101", backend="auto"):
    """Force site −884 high at 2115, then check the entire next western tape."""
    if i not in range(16) or visit not in range(3):
        raise ValueError("expected a phase and a cursor in 0..2")
    future = issue(visit+1, "10110", backend)
    prefix = issue(visit, future, backend)
    row = Row(prefix+word(PHASES[i], WIDTHS[i]), -len(prefix), "01", right)
    points = [(2115+t, SITE, 1) for t in range(47)]
    points.extend(((16992, 165, 38), (PERIOD, -len(future), len(future)+WIDTHS[5])))
    points.extend((PERIOD+t, SITE, 1) for t in range(5500))
    # sample observes the edit tick before the requested intervention.
    change = None if i == 5 else (2115, SITE)
    engine, data = sample(row, points, backend, flip=change)
    if data[0] != str(int(i == 5)):
        raise AssertionError("wrong sensor input")
    if i != 5 and "1"+"".join(data[1:47]) != word(BURST, 47):
        raise AssertionError(("unexpected transient", i))
    if data[47] != word(MESSAGES[5], 38) or data[48] != future + word(PHASES[5], WIDTHS[5]):
        raise AssertionError(("message, continuation or landing", i))
    column = "".join(data[49:])
    for dense in (False, True):
        if detect(column, wide=False, dense=dense) != (2109,):
            raise AssertionError("missing next report")
    return engine, int(data[0]), int(column[2115])


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--visit", type=int, default=2)
    opts = args.parse_args()
    certificate()
    for i in range(16):
        name, old, new = replay(i, opts.visit)
        print(f"{name} label {i:2}  sensor {old} → {new}")
