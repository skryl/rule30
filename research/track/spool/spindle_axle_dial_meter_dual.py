"""A moving octet and a stationary program share the first release bit."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial as dial
from research.track.spool.spindle_axle_dial_meter_guard import (
    MASK, SEAM, _pairs, _rewind, bits, rays,
)
from research.track.spool.spindle_axle_dial_meter_pads import PAD, Release, source

SEED = 0x133929AEBFC48
START = 576
DATE = START+2
STRIDE = 12288


@lru_cache(maxsize=8)
def lower(script):
    """Install two shared rays of history and the stationary program."""
    word = contact.launch(script).data
    word = _rewind(word, 44, _pairs(0xA2B4AAAAB3C, 0x52CCD6AACA2, 44))
    word = _rewind(word+bits(SEED, 53), 102,
                   _pairs(0x9A59EAA6154B51A2F3E52D2A, 0x55651AE51ACCD1530A152B3F, 96))
    word = _rewind(word+bits(MASK, 120), 432, _pairs(*rays(SEAM, 12, 12), 12))
    return word+bits(SEAM, 24)+dial.commands("A")*2


def layout(count, script, *, tail=False):
    """A single q2, 1,024 pads per unit, and one optional payload pad."""
    left = lower(script)
    start = 204-DATE+652-len(left)
    assert start == -411-1152*len(script)-4*DATE
    return Row(left+bits(PAD, 20)*int(bool(tail))+source(count), start, "10")


def observe(count, script, *, tail=False, flip=False, backend="auto"):
    """Read the moving register, the stationary program and its detector."""
    row = layout(count, script, tail=tail)
    edit = (START, 9) if flip else None
    result = contact.replay(row, script, time=DATE, backend=backend, flip=edit)
    # The simulator samples a row before applying an edit at that tick.
    window = [(START+STRIDE*k, 5+STRIDE*k, 5) for k in range(count+1)]
    _, words = sample(row, window, backend=backend, flip=edit)
    visits = [Release(t, int(x[4]), int(x[2]), int(x[:2]+x[3], 2))
              for (t, _, _), x in zip(window, words, strict=True)]
    return result, visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("script", help="H hold, F flip, 0 or 1 write, R read")
    parser.add_argument("--tail", action="store_true", help="append a single payload pad")
    parser.add_argument("--flip", action="store_true", help="flip the first generated pin")
    args = parser.parse_args()
    alarm, visits = observe(args.count, args.script, tail=args.tail, flip=args.flip)
    print(alarm.engine, "contact", DATE, alarm.bit, "register", alarm.register)
    print("reports", *alarm.reports)
    print("tick pin mode octet")
    for visit in visits:
        print(*visit)
