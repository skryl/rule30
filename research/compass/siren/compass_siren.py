"""Compile a marked cyclic tag routine whose first marked read writes 0110.

Two adjacent ones persist in the live queue. Every complete flag emits
two more. Queue observations still require qualified physical launches.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

FLAG = "0110"


def encode(word):
    return "".join(b+"000" for b in binary(word))


def target(p):
    rules = []
    for i, rule in enumerate(p.program.rules):
        rules.extend((FLAG if i == p.mark else encode(rule), FLAG, FLAG, ""))
    return Target(Program(tuple(rules)), 4*p.mark, 4*p.padding)


def alarm(word):
    return "11" in binary(word)


@dataclass(frozen=True)
class Entry:
    pop: int
    phase: int
    tape: str
    appendant: str
    burst: bool


def trace(p, word, steps):
    """Run the compiled source autonomously and check against an independent source."""
    q = target(p)
    w = encode(word)
    original = p.program.states(word, steps//4)
    onset = None
    for i, (k, data) in enumerate(q.program.states(w, steps)):
        if onset is None and i % 4 == 0:
            phase, plain = next(original)
            if k != 4*phase or data != encode(plain):
                raise AssertionError("unmarked boundary changed")
            if phase == p.mark and plain.startswith("1"):
                onset = i+1
        expected = onset is not None and i >= onset
        if alarm(data) != expected:
            raise AssertionError(("wrong onset", i, data, onset))
        out = q.program.rules[k] if data.startswith("1") else ""
        yield Entry(i, k, data, out, alarm(data))


def body(word):
    n = 0
    for b in reversed(binary(word)):
        n = 8*n + 4 + 2*int(b)
    return n


def launch(j, word):
    return (body(word)+1) << j


def lower_word():
    """A compact instance of the arbitrary-panel storage lemma."""
    return Row("11")


def lower(backend="auto", width=96):
    """Measure insertion of 0110 on the empty-header panel, P=32.

    This directly tests the physical insertion lemma on an independent
    panel. It does not emulate a program header on that small board.
    """
    if width < 4:
        raise ValueError("need room for the lower band")
    address = [1, 2, 4, 7]
    prefixes = ("", "0", "01", FLAG)
    indices = {1 << i for i in address}
    indices.update(launch(0, u) for u in prefixes)
    windows = [(32*s+1, 32*s+1-width, width-1) for s in sorted(indices)]
    mode, samples = sample(lower_word(), windows, backend)
    rows = dict(zip(sorted(indices), samples, strict=True))

    def tap(i):
        k = rows[1 << i][:-1].rfind("1")
        if k < 0:
            raise ValueError("increase the band width")
        return k

    old = rows[launch(0, "")]
    new = rows[launch(0, FLAG)]
    if old[tap(2)] == new[tap(2)] or old[tap(2)+1:] != new[tap(2)+1:]:
        raise AssertionError("the old end did not flip as predicted")
    output = []
    for prefix in prefixes[:-1]:
        i = 3*len(prefix)+1
        k = tap(i)
        ref = rows[launch(0, prefix)][k]
        result = new[k]
        output.append((i, k-width, ref, result, int(ref != result)))
    if [r[-1] for r in output] != [0, 1, 1]:
        raise AssertionError("wrong delimiter")
    return mode, (tap(2)-width, old[tap(2)], new[tap(2)]), output


def blink(backend="auto", width=96):
    """At address zero, find the first tap-4 clearance on the compact panel."""
    words = ("", "0000", "1000", FLAG)
    indices = {16}
    for w in words:
        e = launch(0, w)
        indices.update(range(e, e+17))
    windows = [(32*s+1, 32*s+1-width, width-1) for s in sorted(indices)]
    mode, samples = sample(lower_word(), windows, backend)
    rows = dict(zip(sorted(indices), samples, strict=True))
    k = rows[16][:-1].rfind("1")
    if k < 0:
        raise ValueError("increase the band width")
    result = []
    for w in words:
        e = launch(0, w)
        for i in range(1, 17):
            x = rows[e+i]
            if "1" not in x[k+1:-1] and x[-1] == "1":
                result.append((w, i, k-width, int(x[k])))
                break
        else:
            raise AssertionError("missing first clearance")
    return mode, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,,,")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--word", default="1")
    parser.add_argument("--steps", type=int, default=13)
    parser.add_argument("--physical", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    p = Target(Program(tuple(args.rules.split(","))), args.mark)
    for row in trace(p, args.word, args.steps):
        print(row)
    if args.physical:
        mode, contact, probes = lower(args.backend)
        print(mode, "compact storage panel")
        print("top change", contact)
        print("address ray reference actual xor")
        for r in probes:
            print(*r)
        print("word first-clearance ray bit")
        for r in blink(args.backend)[1]:
            print(*r)
