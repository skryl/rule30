"""Two adjacent pairs and seven bounded-speed walkers read Queue.

A walker only tests arrival at a fixed origin. All choices in a lane
use those bits, one adjacent pair and finite control. Times and
positions logged for external replay never feed the decisions.
"""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.local.forward_local import Trial, validate, verify
from research.general.rule30.rule30 import Program


class Marker:
    __slots__ = ("site", "half")

    def __init__(self, ticks):
        self.site, self.half = divmod(ticks, 2)

    def move(self, velocity):
        delta, self.half = divmod(self.half+velocity, 2)
        self.site += delta

    def origin(self):
        return self.site == 0 and self.half == 0


class Sensor:
    """All marker velocities are measured in half-sites per tick."""

    __slots__ = ("x", "y", "z", "shade", "side", "ok", "again", "high", "landing")

    def __init__(self, p):
        self.x, self.y, self.z = Marker(p), Marker(0), Marker(0)
        self.shade = 1
        self.arm()

    @property
    def h(self):
        """Diagnostic used only by the event log and the independent validator."""
        return (2*self.y.site+self.y.half
                + (2*self.x.site+self.x.half if self.high or self.landing else 0))

    def arm(self):
        self.side = None
        self.ok = self.again = self.high = self.landing = False

    def signal(self, raw):
        if self.side is None:
            return None
        if not self.landing:
            if not self.x.origin():
                return None
            self.landing = self.ok = True
            self.high = False
        if not self.y.origin():
            return None
        clear = self.ok and (self.side != 1 or not raw & 1)
        self.x, self.y, self.z = self.z, self.x, self.y
        if self.again:
            self.shade = (2*self.shade) % 7
        if clear:
            self.arm()
            return self.shade
        self.again = True
        self.landing = self.ok = False
        return None

    def move(self, raw):
        if self.side is None:
            if raw == 2:
                self.x.move(-1)
                self.y.move(2 if self.high else 1)
                if self.x.origin():
                    self.x, self.y = self.y, self.x
                    self.shade = (2*self.shade) % 7
                    self.high = True
                return True
            self.side = 1 if raw == 3 else 2
        if self.landing:
            self.ok = self.ok and not raw & self.side
            self.x.move(1)
            self.y.move(-1)
            if self.again:
                self.z.move(1)
        else:
            self.x.move(-1)
            if self.high:
                self.y.move(1)
            self.z.move(2 if self.again else 1)
        return False


def observe(row, size, d, bound):
    if bound < 1:
        raise ValueError("Need a positive replay length")
    result = Trial(row, size, d)
    strip = result.strip
    result.rear, result.front = Sensor(strip.p), Sensor(strip.p)
    ray_f = ray_r = -3
    while True:
        # Environment only. The pairs see the two low bits each.
        if min(ray_f, ray_r) < strip.bottom:
            strip._cover(min(ray_f, ray_r)-63)
        f = (strip.bits >> (ray_f-strip.bottom)) & 3
        r = (strip.bits >> (ray_r-strip.bottom)) & 3
        result.hear(r)
        if result.event(f, bound):
            result.tail.append(f | (r << 2))
            return result
        left_r = result.rear.move(r)
        left_f = result.mode == "read" and result.front.move(f)
        result.walk(left_r)
        result.tail.append(f | (r << 2) | (left_f << 4) | (left_r << 5))
        ray_f -= 2*left_f
        ray_r -= 2*left_r
        strip.tick += 1
        strip.bits ^= (strip.bits >> 1) | (strip.bits >> 2)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=3)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    if args.mark is not None and not 0 <= args.mark < len(p.rules):
        parser.error("Mark outside program")
    trial = observe(encode(p, args.word, args.backend), len(p.rules), len(header(p)), args.events)
    validate(p, args.word, trial)
    for j, e in enumerate(trial.events):
        print(j, e)
    print("bells", trial.bells)
    print("pair samples", 2*len(trial.tail)+len(trial.strip.samples),
          "reported", any(e.reports(args.mark) for e in trial.events))
    if args.verify:
        print("full raw replay", verify(p, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
