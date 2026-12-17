"""Two unmetered Queue pairs with one temporary scout each.

Coordinates, elapsed times and sample logs belong to the environment.
The finite rule sees a periodic strobe, a pair and a coincidence bit.
"""
from argparse import ArgumentParser

from research.forward.local import forward_local as local
from research.compass_queue.overview.compass_queue import encode, header
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program

PAIRS = ("00", "10", "01", "11")


def decide(side, meeting, pair):
    """Return (keep flying, accept). Pair bit 0 is the left cell."""
    if not meeting:
        return pair == 2, False
    return False, bool(pair & 2) and (not side or not pair & 1)


class Lane:
    """Physical coordinates and scout samples. No stored length or run count."""

    def __init__(self, strip, log):
        self.strip = strip
        self.log = log
        self.ray = -3
        self.scout = None

    def read(self):
        return (self.strip.bits >> (self.ray-self.strip.bottom)) & 3

    def visit(self, side):
        if self.scout is None:
            if self.strip.tick % self.strip.p:
                return False
            self.scout = -3
        q = self.scout
        s = self.strip
        pair = (s.bits >> (q-s.bottom)) & 3
        self.log.append((s.tick, s.tick+q, PAIRS[pair]))
        fly, accepted = decide(side, q == self.ray, pair)
        self.scout = q-2 if fly else None
        return accepted

    def left(self):
        self.ray -= 2
        if self.ray < self.strip.bottom:
            self.strip._cover(self.ray-63)


class Probe:
    def __init__(self, lane):
        self.lane = lane
        self.arm()

    @property
    def h(self):
        # Only for the inherited Trial event log and post-run validation.
        return (-3-self.lane.ray)//2

    def arm(self):
        self.side = None
        self.phase = 0

    def signal(self, raw):
        if self.side is None or not self.lane.visit(self.side):
            return None
        return self.phase//self.lane.strip.p

    def move(self, raw):
        if self.side is None:
            if raw == 2:  # 01 moves west in ordinary coordinates.
                self.lane.left()
                return True
            self.side = raw == 3
        self.phase = (self.phase+1) % (7*self.lane.strip.p)
        return False


def observe(row, size, d, bound):
    """Use the serial header, finite table and origin walker from Local."""
    if bound < 1:
        raise ValueError("Need a positive replay length")
    trial = local.Trial(row, size, d)
    strip = trial.strip
    trial.scouts = []
    a, b = Lane(strip, trial.scouts), Lane(strip, trial.scouts)
    trial.front, trial.rear = Probe(a), Probe(b)
    while True:
        f, r = a.read(), b.read()
        trial.hear(r)
        if trial.event(f, bound):
            trial.tail.append(f | (r << 2))
            return trial
        left_r = trial.rear.move(r)
        left_f = trial.mode == "read" and trial.front.move(f)
        trial.walk(left_r)
        trial.tail.append(f | (r << 2) | (left_f << 4) | (left_r << 5))
        strip.tick += 1
        strip.bits ^= (strip.bits >> 1) | (strip.bits >> 2)


def verify(program, word, trial, backend="auto"):
    """Independently check both persistent probes and every scout."""
    local.verify(program, word, trial, backend)
    name, bits = sample(trial.strip.row,
                        ((t, x, 2) for t, x, _ in trial.scouts), backend)
    for window, value in zip(trial.scouts, bits, strict=True):
        if window[2] != value:
            raise AssertionError((window, value))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=3)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    trial = observe(encode(p, args.word, args.backend), len(p.rules), len(header(p)), args.events)
    local.validate(p, args.word, trial)
    for e in trial.events:
        print(e)
    print("scout pairs", len(trial.scouts), "main pairs",
          2*len(trial.tail)+len(trial.strip.samples))
    if args.verify:
        print("direct replay", verify(p, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
