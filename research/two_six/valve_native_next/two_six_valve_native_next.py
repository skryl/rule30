"""One walker reads two causally linked DECY decisions on Rule 30.

The first decision arrives at offset 27. A two-bit temporal word
predicts whether the next DECY also decrements. No source counter
or digit is passed to this three-sample observer.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_loader.two_six_valve_loader import compile_row
from research.two_six.valve_native.two_six_valve_native import PROGRAM, boot


def depth(load, t):
    """Distance west of the moving eastern edge at absolute tick t."""
    if t <= 22:
        return t
    k = t-load
    if k <= 27:
        return 22
    if k <= 97:
        return 23
    if k == 98:
        return 25
    return 26 if k <= 153 else 28


class Readings(NamedTuple):
    first: int
    left: int
    right: int

    @property
    def second(self):
        return int(not self.left and self.right)

    @property
    def modes(self):
        return tuple("third" if b else "stay" for b in (self.first, self.second))


def observe(row, force=None):
    """Observe the launch row. The optional edit affects one site at +27."""
    z = after(row, 27)
    if force is not None:
        if force not in (0, 1):
            raise ValueError("expected a single control bit")
        z = z._replace(value=z.value ^ ((force ^ z.read(22)) << 22))
    u = after(z, 126)
    v = after(u, 40)
    return Readings(z.read(22), u.read(26), v.read(28))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=2)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    row = compile_row(PROGRAM, State(0, args.x, args.y))
    _, u = boot(row, args.max_rays)
    t = u.port.now
    z = u.port.row
    reading = observe(z)
    if u.command[1] != reading.modes[0]:
        raise AssertionError("inconsistent first decision")
    print("loaded", t)
    print("samples", tuple((t+k, t+k+14-depth(t, t+k)) for k in (27, 153, 193)))
    print(reading, reading.modes)
    print("forced low", observe(z, 0).modes, "forced high", observe(z, 1).modes)


if __name__ == "__main__":
    main()
