"""Trace a changing selector through update, address choice and reuse."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG, check
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def gate_inputs(b, c, d):
    return Row(f"{d}{c}{b}"+"0"*11+seed(1, 1, 1).data, -14)


def increment(bits):
    d, c, b = map(int, bits)
    return f"{d ^ (c & b)}{c ^ b}{b}"


@dataclass(frozen=True)
class Decision:
    tick: int
    selector: int
    immediate: bool
    marker: int
    depth: int
    old: int
    new: int
    next_immediate: bool


def probe(row, visits, backend="auto"):
    """Replay each finite row from tick zero with one call to the ordinary runner."""
    width, horizon = 160, 64
    starts = sorted({s+t for s in visits for t in (-32768, 0, 32768)})
    windows = []
    for u in starts:
        windows.append((u-2048+15, u-2048+16, 1))
        windows.extend((u+t, u+t-width, width+32) for t in range(horizon+1))
    engine, frames = sample(row, windows, backend)
    data = dict(zip(windows, frames))

    def frame(s):
        return data[s, s-width, width+32]

    def triple(s):
        return frame(s)[width-14:width-11]

    def scan(s):
        if frame(s)[width+3:] != TAG or any(frame(s)[width-i] != "0" for i in (3, 5, 10)):
            raise AssertionError("missing stamp")
        if triple(s+17) != increment(triple(s)):
            raise AssertionError("controlled increment")
        prior = data[s-2048+15, s-2048+16, 1]
        rays = [frame(s+t)[width-2*t-1:width-2*t+8] for t in range(horizon+1)]
        return check(s, prior, frame(s)[:width+2], rays)

    def transfer(q):
        i = width-q.depth
        first = q.delay+3+q.side
        for t in range(first, horizon):
            a, b, guard = map(int, frame(q.start+t)[i-1:i+2])
            if not guard:
                out, next_guard = map(int, frame(q.start+t+1)[i-1:i+1])
                if out != a ^ b:
                    raise AssertionError("missing CNOT")
                return t-first, not next_guard
        raise AssertionError("increase the finite replay horizon")

    def decision(s):
        before, answer, after = (scan(s+t) for t in (-32768, 0, 32768))
        if (before.depth, before.side, after.depth, after.side) != (13, 0, 13, 0):
            raise AssertionError("update marker")
        if before.new != after.old or before.new == after.new:
            raise AssertionError("reuse")
        wait, immediate = transfer(before)
        if wait != 1 or immediate != (before.new == 0):
            raise AssertionError("selector timing")
        marker = 2*answer.delay-answer.side
        if (marker == 13) != immediate or marker < 13:
            raise AssertionError("marker polarity")
        _, next_immediate = transfer(answer)
        return Decision(s, before.new, immediate, marker, answer.depth, answer.old,
                        answer.new, next_immediate)

    return engine, [decision(s) for s in visits]


def replay(rank=4, count=1, backend="auto"):
    if rank < 4 or count < 1:
        raise ValueError("supply a rank of at least four and a positive visit count")
    visits = [(8192 << rank)*(4*n+1)+t for n in range(count) for t in (-65536, 0)]
    plain = seed(1, 1, 1)
    engine, base = probe(plain, visits, backend)
    depth = base[1].depth
    _, loaded = probe(Row("1"+"0"*(depth-1)+plain.data, -depth), visits, backend)
    _, changed = probe(gate_inputs(0, 1, 0), visits, backend)
    for j, (x, y, z) in enumerate(zip(base, loaded, changed)):
        if x.selector != j % 2 or z.selector != 1-x.selector:
            raise AssertionError("selector schedule")
        if x.selector == 0:
            if x.depth != 15 or x != y:
                raise AssertionError("distant bit affected near reply")
        elif (min(x.depth, y.depth) < 17 or x.depth != depth or x.depth != y.depth
              or x.old == y.old or x.new == y.new or x.next_immediate == y.next_immediate):
            raise AssertionError("distant bit failed to change far reply")
    return engine, (base, loaded, changed)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, default=4)
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, traces = replay(args.rank, args.count, args.backend)
    for label, trace in zip(("base", "far input", "reversed selector"), traces):
        print(engine, label, *trace)


if __name__ == "__main__":
    main()
