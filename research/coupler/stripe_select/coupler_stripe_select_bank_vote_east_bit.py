"""Follow the eastern-bit controller across consecutive physical clock returns."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import encode, measure
from research.general.orbits.orbits import rays, sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Pair:
    sender: int
    receiver: int
    key: int
    memory: int
    answer: int
    enable: int
    old: int
    new: int
    marker: int
    depth: int


def initial(b, key=0, data=0, west=""):
    core = encode("0"+str(b)).data
    return Row(west+str(data)+str(key)+"0"*17+core, -19-len(west))


def replay(b=1, key=0, data=0, through=1048576, backend="auto", west=""):
    row = initial(b, key, data, west)
    tag = "0"*14+encode("0"+str(b)).data
    engine, times = rays(row, tag, through, backend, site=-14)
    dates = [t for t in times if t and t % 32 == 0]
    if len(dates) < 2:
        raise ValueError("include at least two clock returns")
    if dates != list(range(262144, through+1, 262144)):
        raise AssertionError("clock mismatch")
    visits, _ = measure(row, dates, backend)
    windows = []
    for t in [0]+dates:
        windows.extend((t+d, t+d-19, 5) for d in (0, 1, 12, 13, 14))
    _, frames = sample(row, windows, backend)
    raw = {t: tuple(map(int, frame)) for (t, _, _), frame in zip(windows, frames)}
    results = []
    gap = 2 if b else 4
    for i in range(0, len(visits)-1, gap):
        first, second = visits[i:i+2]
        s, t = first.time, second.time
        before = 0 if not i else visits[i-1].time
        z, k, *rest = raw[before]
        if b and results:
            if k != results[-1].answer or raw[s+12][1] != results[-1].answer:
                raise AssertionError("answer did not become the next operand")
        if rest != [0, 0, 0] or (k, z) != (key, data):
            raise AssertionError("controller failed to return")
        if (first.marker, first.depth, first.first, first.wait) != (15, 17, 1, 1):
            raise AssertionError("sender")
        answer = first.second
        if (answer != b ^ k or raw[s+12][1:4] != (1-answer, 1, 1)
                or raw[s+13][3] or raw[s+14][1] != answer):
            raise AssertionError("incorrect CNOT")
        if raw[t] != (z ^ b, answer, 1-b, 1-b, 0):
            raise AssertionError("receiver")
        enable = raw[t][1] | raw[t][2]
        old, new = raw[t][0], raw[t+1][0]
        if enable != 1-(b & k) or new != old ^ enable:
            raise AssertionError("NAND write")
        if not b:
            if (second.marker, second.depth, second.first) != (16, 17, 0):
                raise AssertionError("expected repeat")
        elif answer:
            if (second.marker, second.depth, second.first) != (18, 19, new):
                raise AssertionError("expected adjacent write")
        elif second.depth < 21 or (second.marker == 19) != bool(old):
            raise AssertionError("expected deeper read")
        results.append(Pair(s, t, k, z, answer, enable, old, new, second.marker, second.depth))
        key, data = 1-k, z ^ b
    if len({v.new for v in results}) != 1:
        raise AssertionError("stored value changed")
    return engine, results


def trials(backend="auto", through=524288):
    table = {}
    for b, k, z in product(range(2), repeat=3):
        _, pairs = replay(b, k, z, through, backend)
        x = pairs[0]
        table[b, k, x.old] = x
    if len(table) != 8:
        raise AssertionError("target not independent")
    return table


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=1)
    parser.add_argument("--key", type=int, choices=(0, 1), default=0)
    parser.add_argument("--data", type=int, choices=(0, 1), default=0)
    parser.add_argument("--west", default="")
    parser.add_argument("--through", type=int, default=1048576)
    parser.add_argument("--trials", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, pairs = replay(args.bit, args.key, args.data, args.through, args.backend, args.west)
    for p in pairs:
        print(engine, p)
    if args.trials:
        for bits, v in sorted(trials(args.backend).items()):
            print(bits, "NAND", v.enable, "write", v.new, "depth", v.depth)


if __name__ == "__main__":
    main()
