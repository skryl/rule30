"""The original moving trigger switches an instruction at absolute site 0.

The stationary samples are the same on all inputs of one shape. External
diagnostics locate the moving trigger and the update that it controls. A
suppressed trigger is a separate intervention run. No receiver bit is fed
back by the simulator.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from research.general.grid_revisit import grid_revisit_majority_scan as scan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def install(weights, value, bits, last):
    """The extra string occupies consecutive literal rays beyond every retained pin."""
    binary(bits)
    launcher = scan.install(weights, last)
    core = launcher.row(value << 1)
    row = Row(bits[::-1]+core.data, core.start-len(bits))
    ray = launcher.cut+scan.digit.WIDTH[0]+13
    if -core.start != ray+last:
        raise AssertionError("unexpected extent")
    return row, launcher, ray


@dataclass(frozen=True)
class Update:
    tick: int
    delay: int
    prior: int
    operand: int
    result: int
    pin: int | None


@dataclass(frozen=True)
class Trace:
    engine: str
    release: int
    source: int
    trigger: int
    arrival: int
    offset: int
    stationary: tuple[str, ...]
    program: int
    updates: tuple[Update, ...]

    def first(self, other, site=0):
        if not -2 <= site <= 2:
            raise ValueError("the capture has five columns")
        for t, (a, b) in enumerate(zip(self.stationary, other.stationary)):
            if a[2+site] != b[2+site]:
                return t
        return None


def replay(weights, value, bits="1011001", *, last=None, suppress=False, backend="auto"):
    weights = tuple(weights)
    if last is None:
        last = 96*sum(weights)+1
    row, b, ray = install(weights, value, bits, last)
    program = ray+last+1
    # The stationary window is determined by the shape, before reading the count.
    stationary = [(t, -2, 5) for t in range(program+len(bits)+3)]
    count = sum(w*((value >> k) & 1) for k, w in enumerate(weights))
    if not count:
        raise ValueError("a positive count is required to locate an actual failure")
    j = scan.index((count & -count).bit_length()-1)
    if j+2 > last:
        raise ValueError("the closer cut loses the first three memory cells")
    contact = b.ticks+scan.digit.DELAY[0]+48*count+104
    p = contact-ray+1
    release = contact+j//2+2
    source = p-j//2+1-j%2
    arrival = ray+j
    if arrival != release-source or source >= 0:
        raise AssertionError("wrong front geometry")
    clock = [(contact+t, p+2-t, 2) for t in range(1, j//2+3)]
    probes = sorted(stationary+clock)
    edit = (release, source) if suppress else None
    engine, capture = sample(row, probes, backend, flip=edit)
    seen = dict(zip(probes, capture, strict=True))
    early = tuple(seen[x] for x in clock)
    broken = [t for t, (x, y) in enumerate(zip(early, early[1:]))
              if y != ("01" if x == "00" else "00")]
    if broken != [j//2]:
        raise AssertionError("unexpected first failure")
    trigger = int(early[-1][1-j%2])
    if trigger == int(not (j%2) and early[-2] == "00"):
        raise AssertionError("wrong trigger")
    rows = tuple(seen[x] for x in stationary)
    updates = []
    t = arrival+1
    while t < program+len(bits):
        far, near, prior, choice, _ = map(int, rows[t])
        delay = 1+choice
        operand = (far ^ (1-near)) if choice else near
        result = int(rows[t+delay][2])
        if result != prior ^ operand:
            raise AssertionError("incorrect update")
        k = t+delay-program
        pin = k if 0 <= k < len(bits) else None
        updates.append(Update(t, delay, prior, operand, result, pin))
        t += delay
    return Trace(engine, release, source, trigger, arrival, j, rows, program, tuple(updates))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("value", type=int)
    p.add_argument("--weights", nargs="+", type=int, default=(1, 2, 4, 8))
    p.add_argument("--bits", default="10110010010110")
    p.add_argument("--last", type=int)
    p.add_argument("--backend", default="auto")
    args = vars(p.parse_args())
    b = replay(**args)
    r = replay(**args, suppress=True)
    print(b.engine, "moving bit", b.trigger, "at", b.release, b.source)
    print("first differing ticks at sites 0 and 1", b.first(r), b.first(r, 1))
    print("ordinary", b.updates[0], "suppressed", r.updates[0])
    for u in b.updates:
        if u.pin is not None:
            print(u)


if __name__ == "__main__":
    main()
