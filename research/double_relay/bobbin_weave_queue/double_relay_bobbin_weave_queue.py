"""Source-command replay for Weave's writer and next-reader pairs.

This checks literal cyclic-tag commands. The moving Rule 30 samples
and their physical order use the Lean proofs.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import PREFIX, X, encode, initial_word
from research.general.rule30.rule30 import binary


@dataclass(frozen=True)
class Pair:
    bit: int
    writer: int
    reader: int


def paired(machine, p, word):
    """Check all output letters from this sweep and return their two addresses.

    Each address names the earlier of two successive raw source commands.
    All command numbers are counted from the start of this sweep.
    """
    q, expected = machine.turn(p, word)
    script = "".join(machine.route(p, int(a)) for a in word)
    program = machine.program
    raw = encode(word)
    pivot = len(raw)
    end = pivot + len(script)
    out = []
    seen = 0
    for t, (phase, tape) in enumerate(program.states(raw, end+8*len(expected), 4*p)):
        if t == pivot and (phase != 4*p or tape != script):
            raise AssertionError("first generation")
        if t == end and (phase != 4*q or tape != encode(expected)):
            raise AssertionError("second generation")
        if pivot <= t < end and phase == 2 and tape[:2] in ("01", "10"):
            bit = int(tape[1])
            if bit != int(expected[len(out)]):
                raise AssertionError(("digit", t, tape[:2]))
            out.append(Pair(bit, t, end+8*len(out)))
        if out and t == out[-1].writer+2:
            old = script[t-pivot:]
            if tape != old+encode(expected[:len(out)-1])+X[out[-1].bit]:
                raise AssertionError(("older output", t))
        if end <= t < end+8*len(expected) and (t-end) % 8 == 0:
            x = out[seen]
            if x.reader != t or not tape.startswith(X[x.bit]) or t <= x.writer+1:
                raise AssertionError(("feedback", t, x))
            seen += 1
    if seen != len(expected):
        raise AssertionError("missing reads")
    return q, expected, tuple(out)


def leading(goal):
    """Choose the unique tape of length n+1 with first bit high."""
    for extra in "01":
        w = initial_word(binary(goal)+extra)
        if w.startswith("1"):
            return w
    raise AssertionError("no leading one")


def choices(word, count):
    """Yield global decisions and leading write addresses from one tape."""
    if not binary(word).startswith("1") or count < 0:
        raise ValueError("expected a leading one and nonnegative count")
    p = 0
    for _ in range(count):
        q, output, marks = paired(PREFIX, p, word)
        block = PREFIX.route(p, 1)
        pair = block[3]+block[47]
        offset = marks[0].writer+1-8*len(word)
        if pair != ("10", "01")[p] or offset != (3, 47)[p] or marks[0].bit != 1:
            raise AssertionError("wrong leading branch")
        yield p, len(word), pair, offset
        p, word = q, output


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", nargs="?", default="101")
    cli.add_argument("--rounds", type=int, default=4)
    args = cli.parse_args()
    print("global  width  heads  writer offset")
    for p, width, bits, offset in choices(args.word, args.rounds):
        print(f"{p:6}  {width:5}  {bits:>5}  {offset:13}")
