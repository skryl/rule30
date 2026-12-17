"""Sequential external comparison of vertical Rule 30 post traces."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.track.stripe.track_stripe import install, locate
from research.track.singleton.track_singleton import body


class Event(NamedTuple):
    age: int
    site: int
    bit: int
    sample: int


class Report(NamedTuple):
    backend: str
    heads: list
    pops: list
    completions: list
    halt_sample: int | None


class Horizon(Exception):
    pass


class Narrow(Exception):
    pass


def _scan(tape, rules, until, width, backend, literal):
    row = install(tape)
    edge = locate(row)
    windows = []
    for t in range(until+1):
        windows.append((t, edge+t-width+1, width))
        windows.append((t, 0, t+1 if literal else 1))
    engine, data = sample(row, windows, backend)

    def bit(a, r):
        if a+r > until:
            raise Horizon
        if r+2 >= width:
            raise Narrow
        return data[2*(a+r)][width-3-r]

    def agrees(a, s, d):
        return all(bit(a, r) == bit(s, r) for r in range(d+1))

    if literal:
        # Independent audit of every stationary detector from raw bits.
        # Before its first high the site is outside the support.
        armed = {}
        for i in range(until+1):
            if i+1 > until or data[2*(i+1)+1][i] != "1":
                continue
            assert data[2*i+1][i] == "1"
            for t in range(i+2, until+1):
                if data[2*t+1][i] == "0":
                    armed[i] = t
                    break
        assert armed == {i: i-edge+2 for i in range(0, until+edge-1, 2)}
    trigger = next((t for t in range(until+1) if data[2*t+1][0] == "0"), None)
    seen, primer = set(), {}
    heads, pops, completions = [], [], []
    mode = "waiting"
    current = tape
    halt = None
    try:
        for a in range(2, until+1, 2):
            i = a+edge-2
            d = 0
            while bit(a, d) == bit(0, d):
                d += 1
            if a == trigger:
                assert i == 0
                b = int(bit(a, 1) == "0")
                heads.append(Event(a-1, 0, b, a+1))
                assert b == int(current[0])
                threshold, mode = 1, "pop"
            if mode == "pop" and d > threshold:
                pops.append(a)
                k = len(heads)-1
                rule = rules[k % len(rules)] if b else ""
                current = current[1:]+rule
                assert a == (body(current[:-len(rule)] if rule else current)+1) << (3*(k+1))
                left = body(rule)
                if left:
                    source, length, mode = a, max(seen), "append"
                else:
                    mode = "ready"
            elif mode == "append" and agrees(a, source, length):
                left -= 1
                if not left:
                    mode = "ready"
            if mode == "ready":
                completions.append(a)
                assert a == (body(current)+1) << (3*len(heads))
                if d not in seen:
                    assert not current
                    halt = a+d
                    break
                e = min(r for r in seen if r > d)
                b = int(bit(a, e) == bit(primer[d], e))
                assert b == int(current[0])
                heads.append(Event(a, i, b, a+e))
                threshold, mode = e, "pop"
            if d in seen:
                primer.setdefault(d, a)
            seen.add(d)
    except Horizon:
        pass
    return Report(engine, heads, pops, completions, halt)


def replay(tape, rules, until, backend="auto", width=64, literal=False):
    if width < 3 or not rules or until < 0:
        raise ValueError("invalid width, rules, or horizon")
    while True:
        try:
            return _scan(tape, rules, until, width, backend, literal)
        except Narrow:
            width *= 2


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend, literal=args.literal))
