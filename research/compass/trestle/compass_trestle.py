"""Queue replay with two moving pairs and nine bounded-speed walkers.

The four markers on each lane use coincidences and finite thirds.
The shared walker and serial header use the ForwardLocal protocol.
The environment records positions, times and individual moves for
comparison to a separate full-cone run. None steer a sensor.
"""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.local.forward_local import Trial, validate, verify
from research.general.rule30.rule30 import Program


class Marker:
    __slots__ = ("site", "third")

    def __init__(self, ticks):
        self.site, self.third = divmod(ticks, 3)

    def move(self, velocity):
        delta, self.third = divmod(self.third+velocity, 3)
        self.site += delta

    def meets(self, other):
        return self.site == other.site and self.third == other.third

    def origin(self):
        return self.site == 0 and self.third == 0


class Sensor:
    """Each mutating method receives one adjacent pair, left in bit zero."""

    __slots__ = ("inwards", "outwards", "hand", "spare", "shade",
                 "side", "ok", "again")

    def __init__(self, p):
        # Reached after the fixed P header ticks at speeds +1,0,0,-1 thirds.
        self.inwards = Marker(p)
        self.outwards = Marker(0)
        self.hand = Marker(0)
        self.spare = Marker(-p)
        self.shade = 1
        self.arm()

    @property
    def h(self):
        """Only read by the trial logger and validator."""
        return 3*self.hand.site+self.hand.third

    def arm(self):
        self.side = None
        self.ok = False
        self.again = False

    def signal(self, raw):
        if self.side is None or not self.inwards.origin():
            return None
        clear = (self.ok or self.inwards.meets(self.hand)) and (
            self.side != 1 or not raw & 1)
        self.inwards, self.outwards = self.outwards, self.inwards
        if self.again:
            self.shade = (2*self.shade) % 7
        if clear:
            self.arm()
            return self.shade
        self.again = True
        self.ok = False
        return None

    def move(self, raw):
        if self.side is None:
            if raw == 2:
                self.hand.move(1)
                self.spare.move(3)
                if self.inwards.meets(self.hand):
                    self.inwards, self.spare = self.spare, self.inwards
                    self.shade = (2*self.shade) % 7
                return True
            self.side = 1 if raw == 3 else 2
        self.ok = (self.ok or self.inwards.meets(self.hand)) and not raw & self.side
        self.inwards.move(-1)
        self.outwards.move(2 if self.again else 1)
        if self.again:
            self.spare.move(-1)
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
