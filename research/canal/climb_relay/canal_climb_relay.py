"""Send the final bit of a regenerating Braid Relay to a Climb alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.climb.coupler_climb import prepared
from research.forward_loom_braid.relay.forward_loom_braid_relay import TABLE, board as relay, station
from research.general.orbits.orbits import cone, first, sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Panel:
    modes: tuple[str, ...]
    fresh: str
    active: int
    west: str
    wall: str
    n: int

    @property
    def start(self):
        return len(self.west) + 1

    @property
    def port(self):
        return 123*self.n + 124

    def seed(self, old, pin, east="", right="0"):
        if old not in (0, 1) or pin not in (0, 1):
            raise ValueError("each input must be a bit")
        return Row(self.west + station(old, pin) + binary(east), 1, self.wall, right)


def prepare(modes, fresh, active=1, backend="auto"):
    """Compile using only the program, reset pins and desired polarity."""
    modes = tuple(modes)
    k = len(modes)-1
    if k < 11 or (k-11) % 16 or len(binary(fresh)) != k:
        raise ValueError("use 12+16m modes and one fresh bit per reset")
    n = (29*k+17)//16
    cut = -45*k-15
    # Only the first 15 cells of the final 45-cell instruction are needed.
    reference = relay(0, "0"+fresh+"0", modes, backend=backend)
    source = cone(reference, cut, 15)
    strip = prepared(n, active, int(source[::-1], 2))
    west = strip.data[:107*n+123] + source[:-15]
    return Panel(modes, fresh, active, west, strip.left, n)


def replay(panel, old, pin, east="", right="0", backend="auto", *, veto=False):
    """Check every operation and both stationary vertical words on finite cones."""
    x = panel.seed(old, pin, east, right)
    windows, expected = [], []
    value = old
    for j, (mode, b) in enumerate(zip(panel.modes, str(pin)+panel.fresh)):
        u, s = 29*j, panel.start-16*j
        windows.extend([(u, s, 15), (u+17, s+2, 1)])
        expected.append(station(value, int(b)))
        value = TABLE[mode] >> (2*value+int(b)) & 1
        expected.append(str(value))
    if windows[-1] != (16*panel.n, panel.port, 1):
        raise AssertionError("misaligned final gate")
    name, result = sample(x, windows, backend)
    if result != expected:
        raise AssertionError(next((w, a, b) for w, a, b in zip(windows, result, expected) if a != b))
    flip = (16*panel.n, panel.port) if veto else None
    end = 403*panel.n+360
    seen = tuple(first(x, word, end, backend, site=site, vertical=True, flip=flip)[1]
                 for site, word in [(0, "000"), (-7, "00")])
    due = (end-49, end-36) if (value ^ veto) == panel.active else (None, None)
    if seen != due:
        raise AssertionError((seen, due))
    return name, value, seen


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-m", type=int, default=0, help="number of extra groups of 16 resets")
    args = parser.parse_args()
    count = 16*args.m + 11
    p = prepare(["nor"] + ["keep"]*count, "0"*count)
    print(count, "resets,", p.n*3, "repairs, final gate at", (16*p.n, p.port))
    for d in range(2):
        for b in range(2):
            print("inputs", d, b, "backend, output, first 000 and 00", replay(p, d, b))
