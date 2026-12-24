"""Follow real Rule 30 handoffs until a later marker lies inside their range."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_bounce import antecedent
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import (
    Event, encode, matches, measure,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Bridge:
    sender: Event
    receiver: Event
    dates: tuple
    answers: str
    reference: str


def chain(row, a, last, backend, horizon=128):
    """Read output cells on a live guard path. Fail on a short sample window."""
    first = a.time+a.depth//2+3+a.marker % 2
    width = last+1
    windows = [(t, t-last, width) for t in range(first, first+horizon)]
    _, frames = sample(row, windows, backend)

    def read(t, depth):
        if not first <= t < first+horizon or not 0 <= depth <= last:
            raise AssertionError("increase the guard sample window")
        return int(frames[t-first][last-depth])

    dates, answers = [first], [read(first, a.depth)]
    t = first
    for d in range(a.depth, last):
        z = read(t, d+1)
        while read(t, d-1):
            t += 1
        t += 1
        next_bit = read(t, d+1)
        if next_bit != z ^ answers[-1]:
            raise AssertionError("CNOT handoff failed")
        dates.append(t)
        answers.append(next_bit)
    if answers[:2] != [a.first, a.second]:
        raise AssertionError("wrong start of transfer")
    return tuple(dates), "".join(map(str, answers))


def reference(row, a, b, backend):
    # At b, all sites strictly east of depth a.depth agree with the initial row.
    # Restore zeros down to one cell past the tested marker.
    last = b.marker+1
    target = "0"*last+row.data
    initial = antecedent(target, b.time)
    if not initial.endswith("0"*(a.depth-1)+row.data):
        raise AssertionError("changed the sender's controlling prefix")
    other = Row(initial, -last)
    _, (frame,) = sample(other, [(b.time, b.time-last, len(target))], backend)
    if frame != target:
        raise AssertionError("reference failed to restore")
    (source,), _ = measure(other, [a.time], backend)
    if source.marker != a.marker:
        raise AssertionError("sender moved")
    return chain(other, source, last, backend)[1]


def verify(row, a, b, backend):
    last = b.marker+1
    dates, answers = chain(row, a, last, backend)
    if dates[-1] >= b.time:
        return None
    mask = reference(row, a, b, backend)
    n = b.marker-a.depth
    if answers[:n] != mask[:n] or answers[n] == mask[n]:
        raise AssertionError("first disagreement in wrong position")
    start = b.depth-2-a.depth
    windows = [(t, t-b.depth, b.depth+1) for t in (b.time, b.time+1)]
    _, (old, new) = sample(row, windows, backend)
    for i in range(start+1):
        enable = answers[i:i+2] != mask[i:i+2]
        j = start-i
        if enable != ("1" in old[j+1:j+3]) or enable != (n <= i+1):
            raise AssertionError("incorrect signed OR")
        if int(new[j]) != int(old[j]) ^ enable:
            raise AssertionError("incorrect physical gate")
    if int(new[0]) != b.first:
        raise AssertionError("gate did not supply the new answer")
    return Bridge(a, b, dates, answers, mask)


def replay(word="01111", through=524288, backend="auto"):
    row = encode(word)
    engine, times = matches(row, through, backend)
    if not times:
        raise ValueError("increase --through for this word")
    visits, _ = measure(row, times, backend)
    a = visits[0]
    links = []
    for b in visits[1:]:
        if b.marker < a.depth:
            continue
        bridge = verify(row, a, b, backend)
        if bridge is not None:
            links.append(bridge)
            a = b
    return engine, links


def trials(word, bridge, backend="auto"):
    """Vary three literal cells at the final pair. No changes during a run."""
    row = encode(word)
    a, b = bridge.sender, bridge.receiver
    start = b.depth-2-a.depth
    null = bridge.reference[start:start+2]
    cases = {}
    for bits in product("01", repeat=3):
        initial = Row("".join(bits)+"0"*(b.depth-3)+row.data, -b.depth)
        (u, v), _ = measure(initial, [a.time, b.time], backend)
        if u.marker != a.marker:
            raise AssertionError("first marker changed")
        dates, answers = chain(initial, u, b.depth-1, backend)
        if answers[:start] != bridge.answers[:start] or dates != bridge.dates[:start+2]:
            raise AssertionError("changed the earlier handoffs")
        windows = [(t, t-b.depth, 3) for t in (b.time, b.time+1)]
        _, (old, new) = sample(initial, windows, backend)
        pair = answers[start:start+2]
        flag = pair != null
        if flag != ("1" in old[1:]) or int(new[0]) != int(old[0]) ^ flag:
            raise AssertionError("wrong gate")
        if flag:
            if v.depth != b.depth or v.first != int(new[0]):
                raise AssertionError("active branch")
        elif v.depth <= b.depth:
            raise AssertionError("inactive branch")
        cases[(pair, old[0])] = v.depth
    if len(cases) != 8:
        raise AssertionError("non-independent trial")
    return cases


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="01111")
    parser.add_argument("--through", type=int, default=524288)
    parser.add_argument("--trials", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, links = replay(args.word, args.through, args.backend)
    if not links:
        raise ValueError("increase --through to reach a new marker")
    print(engine, args.word)
    for link in links:
        print(link)
    if args.trials:
        print("first connection", trials(args.word, links[0], args.backend))


if __name__ == "__main__":
    main()
