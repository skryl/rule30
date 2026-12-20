"""A single generated NOR drives a stationary program and a moving octet."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_axle_dial_meter_guard import _rewind, bits
from research.track.spool.spindle_axle_dial_meter_pads import Release

PAD = 0x279EF
TRIT = 0xE6C5
LEAD = 0xE7BF9EF27BC9E7BC9EF27BC5C78774F063D1ED8A74E0F159
FIRST = 157
STRIDE = 12288


@lru_cache(maxsize=8)
def lower(script):
    """The stationary controller and one fixed mask bit end at site 6."""
    return _rewind(contact.launch(script).data, 1, "1")+"1"


def layout(x, y, count, script="R", *, tail=False):
    """Only sites 8 and 7 vary with x and y."""
    if count < 0 or x not in (0, 1) or y not in (0, 1):
        raise ValueError("expected two bits and a nonnegative charge")
    west = lower(script)
    east = (bits(LEAD, 192)+bits(PAD, 20)*(1024*count+int(bool(tail))+1)
            +bits(TRIT, 16))
    return Row(west+str(int(y))+str(int(x))+east, 7-len(west), "10")


def observe(x, y, count, script="R", *, tail=False, flip=False, backend="auto"):
    """Observe the first NOR and all register visits on a supplied physical train."""
    row = layout(x, y, count, script, tail=tail)
    edit = (1, 7) if flip else None
    result = contact.replay(row, script, time=1, backend=backend, flip=edit)
    window = [(FIRST+STRIDE*k, 161+STRIDE*k, 5) for k in range(count+1)]
    _, words = sample(row, window, backend=backend, flip=edit)
    visits = [Release(t, int(u[4]), int(u[2]), int(u[:2]+u[3], 2))
              for (t, _, _), u in zip(window, words, strict=True)]
    return result, visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, choices=[0, 1])
    parser.add_argument("y", type=int, choices=[0, 1])
    parser.add_argument("count", type=int)
    parser.add_argument("--script", default="R", help="H hold, F flip, 0 or 1 write, R read")
    parser.add_argument("--tail", action="store_true", help="append one payload pad")
    parser.add_argument("--flip", action="store_true", help="edit the generated NOR at tick 1")
    args = parser.parse_args()
    alarm, visits = observe(args.x, args.y, args.count, args.script,
                            tail=args.tail, flip=args.flip)
    print(alarm.engine, "generated", alarm.bit, "register", alarm.register)
    print("reports", *alarm.reports)
    print("tick pin mode octet")
    for visit in visits:
        print(*visit)
