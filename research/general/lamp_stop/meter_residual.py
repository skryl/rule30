"""Short q2 train for a stationary serial subtraction with a live remainder."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_pads as pads
from research.track.spool.spindle_axle_dial_meter_guard import SEAM, bits


class Result(NamedTuple):
    engine: str
    contact: int
    control: int
    hits: tuple[int, ...]
    residual: int | None


@lru_cache(maxsize=8)
def receiver(width, value):
    commands = contact.write.block(width, value, value, subtract=True, serial=True)+"R"
    return pads.lower(contact.launch(commands).data, False)


def replay(count, digit, *, width=3, value=5, edit=False, backend="auto"):
    """Look for the arriving q2 every twelve ticks from the residual cut."""
    if not 0 <= digit < width:
        raise ValueError("expected a digit index between 0 and width minus 1")
    pitch = 10+12*digit
    age = 816+1152*digit
    left = receiver(width, value)
    x = Row(left + pads.source(count, stride=pitch), 56-len(left), "10")
    cut = 144+age
    expected = 144+193+1152*width
    delta = 96*pitch
    end = max(expected+20, cut+delta*max(0, count-1))
    # Group windows so a single ordinary forward run produces all observations.
    windows = []
    for t in range(end+1):
        windows.append((t, -36, 44))
        if t >= cut and (t-cut) % 12 == 0:
            windows.append((t, 56+t-24, 40))
    engine, data = sample(x, windows, backend, flip=(cut-1, -10) if edit else None)
    site = [s for s in data if len(s) == 44]
    moving = [s for s in data if len(s) == 40]
    hit = tuple(t for t, s in enumerate(site) if s.startswith(contact.write.WORD))
    residual = None
    for k, w in enumerate(moving):
        if w[:24] != bits(SEAM, 24):
            break
        if w[24:] == bits(pads.Q2, 16):
            residual, phase = divmod(k*12, delta)
            if phase:
                raise AssertionError("unaligned q2")
            break
    return Result(engine, int(site[144][-1]), int(site[cut-1][26]), hit, residual)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("digit", type=int)
    parser.add_argument("--width", type=int, default=3)
    parser.add_argument("--value", type=int, default=5)
    parser.add_argument("--edit", action="store_true")
    print(replay(**vars(parser.parse_args())))
