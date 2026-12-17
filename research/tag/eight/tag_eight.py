"""An eight-phase compiler. These are tag source traces, not physical alarms."""

from argparse import ArgumentParser
from collections import deque

from research.general.rule30.rule30 import Program

ALPHABET = "ABCD"
LETTERS = dict(zip(ALPHABET, ("1000", "0100", "0010", "0001"), strict=True))
HALVING = ("A", "CA", "BD", "DDD")


def encode(tape):
    if not isinstance(tape, str) or set(tape) - set(ALPHABET):
        raise ValueError("expected a word over A, B, C, D")
    return "".join(LETTERS[x] for x in tape)


def compile_table(rules=HALVING):
    if len(rules) != 4:
        raise ValueError("four appendants required")
    return Program(tuple(encode(s) for s in rules) + ("",)*4)


def advance(queue, rules):
    """Append first, delete two. A singleton can use its own output."""
    if queue:
        letter = queue.popleft()
        queue.extend(rules[ALPHABET.index(letter)])
        if queue:
            queue.popleft()


def replay(tape, rounds, rules=HALVING):
    """Check each complete block and any partial block at exhaustion."""
    if rounds < 0:
        raise ValueError("negative number of rounds")
    program = compile_table(rules)
    queue = deque(tape)
    for t, (phase, data) in enumerate(program.states(encode(tape), 8*rounds)):
        if not phase or not data:
            if t:
                advance(queue, rules)
            value = "".join(queue)
            if data != encode(value):
                raise AssertionError((t, value, data))
            yield t, value


def input_word(n, swap=False):
    if n < 0:
        raise ValueError("negative input size")
    return "A"*n + ("CA" if swap else "BD")


def stops(n, swap=False):
    if n < 0:
        raise ValueError("negative input size")
    if not n:
        return False
    divisions = (n & -n).bit_length()-1
    return bool(divisions % 2) != swap


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    parser.add_argument("--swap", action="store_true", help="start with CA")
    parser.add_argument("--rounds", type=int, default=24)
    args = parser.parse_args()
    initial = input_word(args.size, args.swap)
    print("Source commands and complete letter tape")
    for time, value in replay(initial, args.rounds):
        print(time, value or "empty")
    print("Theorem prediction", "halts" if stops(args.size, args.swap) else "live")
