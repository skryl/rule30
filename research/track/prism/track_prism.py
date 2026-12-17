"""Read one literal head and one literal empty bit. Check ternary propagation."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import binary
from research.track.singleton.track_singleton import body
from research.track.stripe.track_stripe import install, locate


class Point(NamedTuple):
    t: int
    x: int
    bit: int


class Trial(NamedTuple):
    age: int
    width: int
    label: int
    head: Point
    lamp: Point
    centers: tuple | None
    trits: tuple | None


class Run(NamedTuple):
    backend: str
    trials: list
    stop: Point | None


def check(raw, d):
    """Three local runs of the smallest needed launch cone.

    raw is in physical order with the source at its eastern end.
    Encode each two-bit result as an integer, eastern rail first.
    """
    if len(raw) < d+2:
        raise ValueError("short launch cone")
    q = d+1
    original = int(raw[-d-2:][::-1], 2)
    states = [original, original ^ (1 << q), original ^ (1 << (q-1))]
    cells = [states]
    for _ in range((d+1)//2):
        states = [(s << 1) ^ (s | s >> 1) for s in states]
        cells.append(states)
    a, b = (d+1)//2, d//2
    return tuple((cells[a][i] >> (q-a) & 1)*2 + (cells[b][i] >> (q-b-1) & 1)
                 for i in range(3))


def replay(tape, rules, until, backend="auto", width=64):
    if until < 0 or width < 2 or not rules:
        raise ValueError("require nonnegative horizon, width >= 2 and a program")
    initial = install(tape)
    tip = -locate(initial)
    schedule = tuple((body(binary(word)), len(word)) for word in rules)
    while True:
        windows = ((t, t-tip+1-width, width) for t in range(until+1))
        engine, raw = sample(initial, windows, backend)
        depth = {}
        for j in range(1, until.bit_length()):
            mark = raw[1 << j][::-1].find("1", 1)
            if mark < 0 or mark+7 > width:
                break
            depth[j] = mark
        else:
            break
        width *= 2

    def at(t, d):
        return Point(t, t-tip-d, int(raw[t][-1-d]))

    def on(age, d):
        return at(age+(d+1)//2, d)

    current = tape
    trials = []
    stop = None
    phase, factor, span, age = 0, 1, 8**len(tape), tip+1
    while age+5*factor <= until:
        j = 3*len(trials)
        near, far = depth[j+1], depth[j+2]
        ref = on(2*factor, far)
        label = 7 if ref.bit else 5
        if age+label*factor+(far+1)//2 > until:
            break
        head = on(age+factor, near)
        lamp = on(age+label*factor, far)
        assert ref.t < lamp.t and head.t < lamp.t
        assert abs(head.x-lamp.x) <= lamp.t-head.t
        if trials:
            prev = trials[-1].lamp
            assert prev.t < head.t and abs(prev.x-head.x) <= head.t-prev.t
        # Only the two scheduled raw bits drive the cursor. The remaining
        # code compares them to the source and tests the alternate probe.
        assert head.bit == (current.startswith("1"))
        assert lamp.bit == (not current)
        centers = trits = None
        probe = age+7*factor
        if probe+(far-1)//2 <= until:
            centers = tuple(at(probe+(d-1)//2, d) for d in (near, far))
            assert centers[0].bit == head.bit
            assert (not any(p.bit for p in centers)) == bool(lamp.bit)
            trits = check(raw[probe], far)
            assert (len(set(trits)) == 3) == bool(lamp.bit)
            for d in range(far+6):
                got = check(raw[probe], d)
                if probe+(d+1)//2 <= until:
                    one, two = (d+1)//2, d//2
                    expected = 2*at(probe+one, 2*one).bit + at(probe+two, 2*two+1).bit
                    assert got[0] == expected
                if not lamp.bit and d >= far:
                    assert len(set(got)) < 3
        trials.append(Trial(age, factor, label, head, lamp, centers, trits))
        if lamp.bit:
            stop = lamp
            break
        code, length = schedule[phase] if head.bit else (0, 0)
        age += factor*(1 if head.bit else 3) + span*code
        span <<= 3*length
        factor <<= 3
        current = current[1:]+(rules[phase] if head.bit else "")
        phase = (phase+1) % len(schedule)
    return Run(engine, trials, stop)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    args = parser.parse_args()
    for tape, program in (("1", ("0",)), ("01", ("0", "10")), ("11", ("0", "10"))):
        out = replay(tape, program, args.until, args.backend)
        print(tape, program, out.backend)
        for row in out.trials:
            print(row)
        print("Selected stop", out.stop)
