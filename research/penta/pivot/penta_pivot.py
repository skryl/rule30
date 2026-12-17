"""Five packet states and a fresh generated instruction on every return."""
from argparse import ArgumentParser
from functools import cache

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS

CLOCK = 140453
KEY = 36726 + 131072
ACTION = ((2, 0, 1, 4, 3), (1, 4, 0, 2, 3))
CHANGED = ((0, 2, 2, 3, 0), (2, 3, 2, 0, 0))


def generated(b, s):
    return int(s in (4, 3 if b else 0))


@cache
def library():
    """Find a control of exactly eleven blocks for each permutation."""
    words = {tuple(range(5)): ()}
    for _ in range(11):
        next_words = {}
        for table, program in words.items():
            for b, action in enumerate(ACTION):
                next_words.setdefault(tuple(action[i] for i in table), program+(b,))
        words = next_words
    assert len(words) == 120
    return words


def original(b):
    """Execute the old five-state command and retain both comparison taps."""
    return b, 0, 1, 0, 0, 1


@cache
def west(word, backend="auto"):
    def put(tape, q, width=19):
        return inverse(13, tape+bits(_evolve(q, 13), width), backend)
    tape = ""
    for b in reversed(word):
        tape = put(put(tape, CLOCK), CLOCK)
        tape = put(tape, KEY, 18)[:-2]
        tape = put(tape, CLOCK+(b << 18))
    return tape


def windows(n):
    for i in range(n):
        t, j = 52*i, -21*i
        yield t, j-1, 9
        yield t+7, j, 1
        yield t+8, j-1, 1
        yield t+13, j-22, 19
    yield 52*n, -21*n, 8


def replay(program, s, backend="auto", *, edit=None, east=""):
    n = len(program)
    if s not in range(5) or any(b not in (0, 1) for b in program):
        raise ValueError("need a binary program and an initial phase in 0..4")
    if edit is not None and not 0 <= edit < n:
        raise ValueError("edit outside program")
    stock = west(tuple(program), backend)
    assert len(stock) == 73*n
    row = Row(stock+bits(PACKETS[s], 8)+east, -len(stock))
    change = None if edit is None else (52*edit+13, -21*edit-4)
    engine, values = sample(row, windows(n), backend, flip=change)
    states = [s]
    for i, b in enumerate(program):
        register, low, high, opcode = values[4*i:4*i+4]
        assert register == str(int(b))+bits(PACKETS[s], 8)
        assert int(low) == int(b or s != 4)
        assert int(high) == int(not b and s == 4)
        assert opcode == bits(KEY+(generated(b, s) << 18), 19)
        s = (CHANGED if i == edit else ACTION)[b][s]
        states.append(s)
    assert values[-1] == bits(PACKETS[s], 8)
    return engine, states


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="?", default="001001")
    parser.add_argument("--phase", type=int, default=4)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--all", action="store_true", help="replay all 120 permutations")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.all:
        for table, word in library().items():
            for s in range(5):
                engine, states = replay(word, s, args.backend)
                assert states[-1] == table[s]
        print(engine, "120 permutations, 600 complete orbits")
        return
    program = tuple(map(int, args.program))
    engine, states = replay(program, args.phase, args.backend, edit=args.edit)
    print(f"{engine}, {len(program)*52} ticks")
    print("step  mode  before  tick  site  wire  after")
    for i, b in enumerate(program):
        print(f"{i:4}  {b:4}  {states[i]:6}  {52*i+13:4}  {-21*i-4:4}  "
              f"{generated(b, states[i]):4}  {states[i+1]:5}",
              "*" if i == args.edit else "")


if __name__ == "__main__":
    main()
