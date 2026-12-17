"""A nonempty source compiler for the single-row Bell observer.

Physical runs start from ordinary Bell inputs with the compiled table
and packed tape. The stream comparison and edge finding remain external.
"""

from argparse import ArgumentParser
from itertools import chain, zip_longest

from research.compass_bell.overview import compass_bell as bell
from research.compass.seal.compass_seal import Entry, replay, serial
from research.general.rule30.rule30 import Program, binary


def encode(word):
    return "".join(b+"0" for b in binary(word))


def flag(p):
    return "01"+"0"*(2*p.size-2)


def load(p, word):
    return encode(word)+flag(p)


def target(p):
    rules = tuple(r for a in p.program.rules for r in (encode(a), flag(p)))
    return bell.Target(Program(rules), 2*p.mark, 2*(p.padding+p.size))


def output(p, used):
    phase = 0
    for b in binary(used):
        if b == "1":
            yield from p.program.rules[phase]
        phase = (phase+1) % p.size


def compare(p, word, used, tape):
    """Compare two forward streams with no sensing between their positions."""
    queue = chain(binary(used), binary(tape))
    emissions = chain(binary(word), output(p, used))
    return all(a == b for a, b in zip_longest(queue, emissions))


def command(row):
    """A syntactic check on a single absolute edge pair and the raw pulse."""
    span = row.right-row.left-8
    old = (4-row.left-row.right)//64
    if span % 64 != 2 or old < 1:
        return None
    try:
        p, _, word = bell.readout(64*old)
        j, n = bell.split(span)
        _, payload = bell.end_data(n)
        used = bin(payload+1)[3:][::-1][:j]
        _, _, tape = bell.readout(span, p)
    except ValueError:
        return None
    if serial(p, used, tape) != span//64 or not compare(p, word, used, tape):
        return None
    return Entry(p, word, used, tape, row.bit)


def alarm(row):
    return row.bit and command(row) is not None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,,,")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--word", default="1")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("ticks", nargs="*", type=int, default=[0, 1, 2, 97])
    args = parser.parse_args()
    p = bell.Target(Program(tuple(args.rules.split(","))), args.mark)
    mode, rows = replay(target(p), load(p, args.word), args.ticks, backend=args.backend)
    print(mode, "period and edge laws")
    for t, row in zip(args.ticks, rows, strict=True):
        print(t, "raw", row.bit, "accepted", command(row) is not None, "alarm", alarm(row))
