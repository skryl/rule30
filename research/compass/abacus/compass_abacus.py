"""Compile and replay two-counter programs on ordinary cyclic tag systems.

The full replay checks every tag step and Queue strobe arithmetic. The
optional raw Rule 30 illustration uses a separate, small two-entry table.
"""
import argparse
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, header, launch
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


@dataclass(frozen=True)
class State:
    pc: int
    a: int
    b: int

    def __post_init__(self):
        if min(self.pc, self.a, self.b) < 0:
            raise ValueError("machine coordinates must be natural numbers")

    @property
    def amount(self):
        return 2**self.a * 3**self.b


STOP = ("stop",)
TRANSFER = (("dec", "a", 2, 1), ("inc", "b", 0))


def fetch(program, pc):
    return program[pc] if pc < len(program) else STOP


def execute(program, state):
    """One direct machine instruction, with None for a missing instruction."""
    op = fetch(program, state.pc)
    if op == STOP:
        return None
    k = int(op[1] == "b")
    values = [state.a, state.b]
    dest = op[2]
    if op[0] == "inc":
        values[k] += 1
    elif values[k]:
        values[k] -= 1
        dest = op[3]
    return State(dest, *values)


def validate(program):
    for op in program:
        if op == STOP:
            continue
        if not op or len(op) != {"inc": 3, "dec": 4}.get(op[0]):
            raise ValueError("expected stop, inc or dec with its targets")
        if op[1] not in ("a", "b") or any(type(j) is not int or j < 0 for j in op[2:]):
            raise ValueError("expected counter a or b and natural jump targets")


def location(program, pc):
    return 4*min(len(program), pc)


def datum(program):
    return "01" + "0"*(4*len(program)+6)


def tape(program, state):
    return datum(program)*state.amount + "10"


def encode(program, state):
    return "0"*location(program, state.pc) + tape(program, state)


def compile_table(program):
    """Construct all 24*(len(program)+2) appendants, including the last mark."""
    validate(program)
    data = datum(program)
    period = 6*len(data)
    work = "1" + "0"*(period-1)
    rules = []
    for r in range(6):
        for i in range(len(program)+1):
            q = location(program, i) + r*len(data)
            op = fetch(program, i)
            factor, residual = 1, 0
            if op == STOP:
                trailer = "0"*(period-q-3) + "1"
                digit = 0
            else:
                prime = 2 if op[1] == "a" else 3
                dest = op[2]
                if op[0] == "inc":
                    digit = prime
                else:
                    digit = int((r+1) % prime == 0)
                    residual = r % prime
                    if residual:
                        factor = prime
                    else:
                        dest = op[3]
                trailer = "01" + "0"*(period+location(program, dest)-q-4)
            rules.extend((trailer, work*digit, data*factor, data*residual+"10"))
        rules.extend(("",)*4)
    return Program(tuple(rules))


@dataclass(frozen=True)
class Checkpoint:
    step: int
    pops: int
    state: State


@dataclass(frozen=True)
class Result:
    period: int
    visits: tuple[Checkpoint, ...]
    pops: int
    marker: int | None
    header_bits: int
    tick_bits: int | None


def replay(program, state, steps=10):
    """Compare a direct interpreter with ordinary single tag pops.

    steps bounds the number of non-stop instructions. A stop at the
    boundary is drained. Queue launch ages are tracked in strobe units.
    """
    if steps < 0:
        raise ValueError("negative transition count")
    table = compile_table(program)
    period = len(table.rules)
    initial = encode(program, state)
    data_bits = len(header(table))
    amounts = tuple(body(v) for v in table.rules)
    phase, word, n, unit = 0, initial, 0, 1
    age = origin = launch(0, initial)
    visits = []

    def consume(count, terminal=False):
        nonlocal phase, word, n, age, unit
        for j in range(count):
            if not word:
                raise AssertionError(("early empty tape", n))
            final = terminal and j+1 == count
            stage = age + unit
            power = stage.bit_count() == 1 and (stage.bit_length()-1) % 3 == 0
            mark = phase == period-1 and word[0] == "1"
            if (word == "1", mark, power) != (final,)*3:
                raise AssertionError(("wrong terminal signature", n, phase, word))
            if word[0] == "1":
                age += unit + (amounts[phase] << (3*(n+len(word))))
                word = word[1:] + table.rules[phase]
            else:
                age += 3*unit
                word = word[1:]
            phase = (phase+1) % period
            n += 1
            unit <<= 3
        if age != launch(3*n, word):
            raise AssertionError(("launch arithmetic", n))

    consume(location(program, state.pc))
    for step in range(steps+1):
        if (phase, word) != (location(program, state.pc), tape(program, state)):
            raise AssertionError(("snapshot mismatch", n, state, phase, word))
        visits.append(Checkpoint(step, n, state))
        following = execute(program, state)
        if following is None:
            consume(len(word))
            if word != "0"*(period-phase-1)+"1":
                raise AssertionError(("bad stop trailer", n, word))
            consume(len(word), terminal=True)
            if (phase, word, age) != (0, "", 8**n):
                raise AssertionError(("bad final launch", n, phase, word))
            bits = (age-origin).bit_length() + max(1, data_bits) + 4
            return Result(period, tuple(visits), n, n-1, data_bits, bits)
        if step == steps:
            break
        consume(len(word))
        consume(len(word))
        state = following
    return Result(period, tuple(visits), n, None, data_bits, None)


def illustration(backend=None):
    """Exact moving strip, optional independent full cone of a small table.

    01 reaches the marked singleton on pop 1. Input 10 cycles unchanged
    after two pops. Their unfiltered power-of-eight ages give the same taps.
    """
    table = Program(("10", ""))
    q = Board(0, header(table))
    taps = q.offsets(7)[-3:]
    depth = taps[-1]
    width = depth + len(q.header)
    start = int(q.header[::-1], 2) << depth
    rows, observations = {}, []
    for w in ("10", "01"):
        origin = launch(0, w)
        stamp = q.P*origin+1
        raw = evolve(start, stamp)
        observations.append((stamp, raw))
        time = q.P*(64-origin)
        out = evolve(raw, time)
        taps_word = "".join(str(out >> (depth-d) & 1) for d in taps)
        rows[w] = time, taps_word
        if taps_word != "001":
            raise AssertionError(("unexpected taps", w, taps_word))
    observations.append((q.P*64+1, out))
    used = "right-moving strip"
    if backend:
        used, checks = sample(Row(q.header),
                              [(t, t-depth, width) for t, _ in observations], backend)
        if checks != [f"{v:0{width}b}"[::-1] for _, v in observations]:
            raise AssertionError("full cone and strip disagree")
    return used, rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=int, default=1)
    parser.add_argument("--b", type=int, default=0)
    parser.add_argument("--steps", type=int, default=10)
    parser.add_argument("--illustration", action="store_true")
    parser.add_argument("--native", choices=("avx512", "avx2", "scalar"))
    args = parser.parse_args()
    print(replay(TRANSFER, State(0, args.a, args.b), args.steps))
    if args.illustration or args.native:
        print("small table", illustration(args.native))
