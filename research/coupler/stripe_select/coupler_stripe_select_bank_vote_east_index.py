"""Compile answer words and replay their first accepted address in native Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_bounce import antecedent
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import (
    encode, measure,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bridge import chain
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_route import (
    follow, replay,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def prefix(east, other, mask):
    """Temporal column assuming zero initially. Time increases toward high bits."""
    column = ((east | other) << 1) & mask
    step = 1
    while step < mask.bit_length():
        column ^= (column << step) & mask
        step *= 2
    return column


def lead(data, mask):
    a = b = 0
    for bit in reversed(data):
        x = prefix(a, b, mask)
        a, b = (x ^ mask if bit == "1" else x), a
    return a, b


@dataclass(frozen=True)
class Task:
    initial: str
    start: int
    read: int
    duration: int
    mask: int
    east: int
    other: int
    reference: str


def setup(base, source, pairs, backend):
    s = source.time
    read = s+source.depth//2+3+source.marker % 2
    duration = 4*s
    initial = "0"*(source.depth-1)+base.data
    last = source.depth+2*pairs
    raw = antecedent("0"*last+base.data, duration)
    if not raw.endswith(initial):
        raise AssertionError("reference changed the protected prefix")
    other = Row(raw, -last)
    (u,), _ = measure(other, [s], backend)
    if u.marker != source.marker:
        raise AssertionError("reference moved the source")
    _, ref = chain(other, u, last+1, backend, 128+20*pairs)
    mask = (1 << (duration+1))-1
    a, b = lead(initial, mask)
    return Task(initial, s, read, duration, mask, a, b, ref[:-1])


def prepare(task, desired, terminal):
    """One initial bit per supplied answer, plus a final answer and independent data."""
    a, b, t = task.east, task.other, task.read
    prescribed = desired+str(1-int(task.reference[-1]))
    sites = []
    for bit in prescribed:
        column = prefix(a, b, task.mask)
        initial = int(bit) ^ ((column >> t) & 1)
        sites.append(str(initial))
        if initial:
            column ^= task.mask
        guard = (~a & task.mask) >> t
        if not guard:
            raise AssertionError("increase the choice of source depth")
        t += (guard & -guard).bit_length()
        a, b = column, a
    # The companion after the final answer stays zero initially.
    a, b = prefix(a, b, task.mask), a
    sites.append("0")
    last = prefix(a, b, task.mask)
    sites.append(str(terminal ^ (last >> task.duration)))
    return "".join(reversed(sites))+task.initial


def cases(reference, every):
    if every:
        yield from map("".join, product("01", repeat=len(reference)))
        return
    yield reference
    for i, bit in enumerate(reference):
        yield reference[:i]+str(1-int(bit))+reference[i+1:]


def launch(word="01111", pairs=1, step=0, through=524288, every=False, backend="auto"):
    if pairs < 0 or step < 0:
        raise ValueError("supply nonnegative --pairs and --step")
    base = encode(word)
    engine, route = replay(word, through, backend)
    if step >= len(route.scans) or 4*route.scans[step].time > through:
        raise ValueError("increase --through to include the requested receiver")
    p = route.scans[step]
    task = setup(base, p, pairs, backend)
    ref = task.reference[:-1]
    stop = p.depth+2*pairs+2
    results = {}
    for desired in cases(ref, every):
        k = next((i for i, b in enumerate(desired) if b != ref[i]), len(ref))
        for c in (0, 1):
            initial = Row(prepare(task, desired, c), -stop)
            path = follow(initial, route.scans[0].time, task.duration, backend)
            if len(path.scans) != step+2 or path.consumed[:step] != route.consumed[:step]:
                raise AssertionError("earlier history changed")
            for src, old in zip(path.scans[:-1], route.scans):
                if (src.time, src.marker) != (old.time, old.marker):
                    raise AssertionError("earlier marker moved")
            a, q = path.scans[-2:]
            dates, outputs = chain(initial, a, stop-1, backend, 128+20*pairs)
            if dates[-1] >= 3*p.time or outputs[:-2] != desired or outputs[-2] == task.reference[-1]:
                raise AssertionError("late or different output word")
            if q.time != task.duration or q.marker != p.depth+k or q.depth != p.depth+2*(k//2+1):
                raise AssertionError("incorrect first difference")
            _, (data,) = sample(initial, [(q.time, q.time-stop, 1)], backend)
            if int(data) != c or (q.depth == stop) != (desired == ref):
                raise AssertionError("terminal test")
            if desired == ref and q.first != 1-c:
                raise AssertionError("terminal response")
            results[desired, c] = q.marker, q.depth, q.first
    return engine, p, ref, results


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="01111")
    parser.add_argument("--through", type=int, default=524288)
    parser.add_argument("--pairs", type=int, default=1)
    parser.add_argument("--step", type=int, default=0)
    parser.add_argument("--all", action="store_true", help="test all words instead of one per address")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    result = launch(args.word, args.pairs, args.step, args.through, args.all, args.backend)
    engine, source, reference, answers = result
    print(engine, source, "reference", reference)
    print("trials", len(answers), "markers", sorted({v[0] for v in answers.values()}))
    for key, triple in list(answers.items())[:8]:
        print(key, triple)


if __name__ == "__main__":
    main()
