"""Two physical registers on the same carrier, a lag and a reusable marker."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop.carrier29 import plates
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


ENTRY = ("01101111", "01110111")
USE = "00011101111"
RELEASE = "01111"
MARK = ("21212121212200", "12202122121202020")


class Job(NamedTuple):
    bit: int
    weight: int

    def code(self):
        if self.bit not in (0, 1) or self.weight < 0:
            raise ValueError("expected a bit and a nonnegative weight")
        return ENTRY[self.bit] + USE*self.weight + RELEASE


class Signal(NamedTuple):
    count: int
    bit: int


class Observation(NamedTuple):
    engine: str
    pins: tuple
    contacts: tuple
    total: int


@cache
def field(code, phase):
    chunks = []
    for c in code:
        chunks.append(plates(int(c))[(1+phase) % 29])
        phase += c == "0"
    return "".join(reversed(chunks))


def board(bits, jobs):
    """Slot positions and phases depend on lengths and weights only."""
    src = counter.board(bits)
    phase = 23+5*len(bits)
    chunks = []
    for job in jobs:
        chunks.append(field(job.code(), phase % 29))
        phase += 3+4*job.weight
    patch = "".join(reversed(chunks))
    return Row(patch+src.data, src.start-len(patch), src.left, src.right)


def observe(bits, jobs, index=None, backend="auto"):
    """Sample both registers after every use, optionally changing one live pin."""
    jobs = tuple(jobs)
    row = board(bits, jobs)
    if index is not None and not 0 <= index < len(jobs):
        raise ValueError("job index out of range")
    windows = set()
    taps = []

    def schedule(n, t, k, width):
        choices = []
        for j in range(k+1):
            tick = t+29*j
            keys = [(u, u+1-n, 2) for u in range(tick, tick+width)]
            windows.update(keys)
            choices.append(keys)
        return choices

    # All possible observation dates are chosen from sizes alone. Only the
    # optional intervention needs the physical start date of the chosen slot.
    edit = None
    t, n, bound = 6+488*len(bits), counter.port(len(bits)), len(bits)
    for i, job in enumerate(jobs):
        pins = []
        for k in range(bound+1):
            pin = [(u, u-n-143, 1) for u in (t+29*k, t+29*k+94)]
            windows.update(pin)
            pins.append(pin)
        if i == index:
            prior = bits.count("1")+sum(a.weight*a.bit for a in jobs[:i])
            edit = pins[prior][1][:2]
        contacts = [schedule(n+328+481*r, t+230+344*r, bound+r, max(map(len, MARK)))
                    for r in range(job.weight+1)]
        taps.append((pins, contacts))
        n += 527+481*job.weight
        t += 374+344*job.weight
        bound += job.weight
    out = schedule(n, t, bound, 4)
    windows = sorted(windows)
    engine, samples = sample(row, windows, backend, flip=edit)
    raw = dict(zip(windows, samples))

    def read(choices, released=False):
        # At every possible start, the dormant carrier trit equals zero.
        for k, keys in enumerate(choices):
            if raw[keys[0]] == "00":
                continue
            code = "".join("2" if raw[key][0] == "1" else raw[key][1] for key in keys)
            bit = int(code[0] == "1")
            if not code.startswith("2121" if released else MARK[bit]):
                raise AssertionError((keys[0], code))
            return Signal(k, bit)
        raise AssertionError("no marker in the permitted interval")

    pins, groups = [], []
    for before, choices in taps:
        group = tuple(read(x) for x in choices)
        groups.append(group)
        pins.append("".join(raw[key] for key in before[group[0].count]))
    return Observation(engine, tuple(pins), tuple(groups), read(out, True).count)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="initial tally word")
    parser.add_argument("jobs", nargs="*", help="b*weight, e.g. 1*4")
    parser.add_argument("--flip", type=int, help="optional zero-based job index")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    jobs = [Job(*map(int, s.split("*"))) for s in args.jobs]
    sample_run = observe(args.bits, jobs, args.flip, args.backend)
    print(sample_run.engine)
    for job, pin, visits in zip(jobs, sample_run.pins, sample_run.contacts):
        print(job, "pin", pin, "visits", *visits)
    print("released", sample_run.total)


if __name__ == "__main__":
    main()
