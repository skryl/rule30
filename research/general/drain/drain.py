"""Turn a marked cyclic tag system into an ordinary empty-queue program.

The output consists solely of a binary cyclic table and an initial word.
The source interpreter and checkpoint decoder below check that output.
They are never invoked by the compiled binary machine.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cached_property
import re

from research.compass_bell.overview.compass_bell import Target
from research.general.rule30.rule30 import Program, binary


BITS = "01"
LETTERS = "01!_+"  # data, warning, inactive and active timer
END = len(LETTERS)
WIDTH = END + 2
COMPUTE, CHECK, TIMER = range(3)


def capacity(n):
    return 1 << (max(1, n)-1).bit_length()


def hot(n, offset):
    if not 0 <= offset < n:
        raise ValueError("bit outside block")
    return "0"*offset + "1" + "0"*(n-1-offset)


def weight(job, a):
    return int(a in (BITS, "!", "+")[job])


def site(q, job, copy=False):
    return (2*(3*q+job)+int(copy))*WIDTH


@dataclass(frozen=True)
class Compiler:
    target: Target

    @property
    def stride(self):
        return 6*self.target.size*WIDTH+1

    @property
    def period(self):
        return 2*self.target.size*self.stride

    @property
    def growth(self):
        return capacity(self.target.padding)

    def block(self, job, a):
        return hot(self.period + self.stride*weight(job, a), LETTERS.index(a))

    def encode(self, job, v):
        return "".join(self.block(job, a) for a in v)+hot(WIDTH, END)

    def seed(self, word):
        return self.encode(COMPUTE, binary(word)+"+"*capacity(len(word)))

    def switch(self, job, q, r):
        if job == COMPUTE:
            return CHECK, (q+r) % self.target.size
        if job == CHECK:
            return None if r % 2 else (TIMER, q)
        return (COMPUTE if r % 2 else CHECK), q

    def emit(self, job, q, r, a):
        if job == COMPUTE:
            i = (q+r) % self.target.size
            if a == "1":
                return ("!" if i == self.target.mark else "") + self.target.program.rules[i]
            return "+"*self.growth if a in "_+" else ""
        if job == CHECK and a == "!" and r % 2 == 0:
            return ""
        if job == TIMER and a == "+" and r % 2 == 0:
            return "_"
        return a

    def rule(self, n):
        if n+1 == self.period:
            return ""
        r, u = divmod(n, self.stride)
        j, i = divmod(u, WIDTH)
        q, job = divmod(j//2, 3)
        q %= self.target.size
        # The spare column decodes by the same default as Drain.letters.
        a = LETTERS[i] if i < END else "+"
        dst = self.switch(job, q, r)
        if j % 2:
            if i == END:
                return hot(WIDTH, END) if dst else hot(self.period, self.period-1)
            return self.block(dst[0], a) if dst else ""
        if i == END:
            dest = site(dst[1], dst[0]) if dst else 0
            return hot(2*self.period+dest-(r*self.stride+site(q, job, True)), END)
        return "".join(hot(self.period, LETTERS.index(b)) for b in self.emit(job, q, r, a))

    @cached_property
    def program(self):
        return Program(tuple(self.rule(i) for i in range(self.period)))


@dataclass(frozen=True)
class Checkpoint:
    pop: int
    source_step: int
    phase: int
    word: str
    clocks: int


@dataclass(frozen=True)
class Result:
    pops: int
    first_mark: int | None
    visits: tuple[Checkpoint, ...]
    counts: tuple[int, ...]
    terminal: int | None


class Binary:
    """One full revolution of the current tape, skipping zero runs.

    A one appends the current rule. No new bits are visited in the same
    revolution. Every singleton one and high bit in the last slot is
    checked individually, including possible events in a zero run's tail.
    """

    def __init__(self, table, word):
        self.table = table
        self.bits = word
        self.pops = 0

    def turn(self, final=False):
        rules = self.table.rules
        old = self.bits
        out = []
        if not old:
            raise AssertionError("premature empty queue")
        for hit in re.finditer("1", old):
            phase = (self.pops+hit.start()) % len(rules)
            single = hit.end() == len(old) and not out
            if (phase == len(rules)-1, single) != (final, final):
                raise AssertionError(("spurious pulse", phase, single))
            if rules[phase]:
                out.append(rules[phase])
        self.bits = "".join(out)
        self.pops += len(old)
        if bool(self.bits) == final:
            raise AssertionError("wrong empty-queue status")

    def sweep(self):
        self.turn()
        self.turn()

    def read(self, compiler, job, phase):
        slot = self.pops % len(self.table.rules)
        if slot != site(phase, job):
            raise AssertionError(("checkpoint phase", self.pops, slot, phase, job))
        i, v = 0, []
        while i < len(self.bits)-WIDTH:
            j = self.bits.find("1", i)-i
            if j < 0 or j >= END:
                raise AssertionError(("malformed symbol", i, j))
            a = LETTERS[j]
            i += compiler.period+compiler.stride*weight(job, a)
            v.append(a)
        letters = "".join(v)
        if compiler.encode(job, letters) != self.bits:
            raise AssertionError("noncanonical tape")
        return letters


def replay(compiler, word, passes=1):
    """Bounded comparison with single source steps, never a divergence test."""
    if passes < 0:
        raise ValueError("negative number of passes")
    p = compiler.target
    runner = Binary(compiler.program, compiler.seed(word))
    phase = step = 0
    clocks = capacity(len(word))
    visits, counts = [], []
    for turn in range(passes+1):
        data = runner.read(compiler, COMPUTE, phase)
        if not data.startswith(word) or len(data) != len(word)+clocks or set(data[len(word):])-set("_+"):
            raise AssertionError("wrong source word or clock count")
        visits.append(Checkpoint(runner.pops, step, phase, word, clocks))
        if turn == passes:
            break
        marks = []
        for i, (phase, x) in enumerate(p.program.states(word, len(word), phase)):
            if i < len(word) and phase == p.mark and x.startswith("1"):
                marks.append(step+i)
        step += len(word)
        word, clocks = x, clocks*compiler.growth
        runner.sweep()
        remaining = len(marks)
        live = clocks
        while True:
            v = runner.read(compiler, CHECK, phase)
            if v.replace("!", "") != word+"".join(a for a in v if a in "_+"):
                raise AssertionError("wrong check data")
            if (v.count("!"), v.count("+"), v.count("_")) != (remaining, live, clocks-live):
                raise AssertionError("wrong mark or clock count")
            counts.append(remaining)
            runner.sweep()
            if remaining % 2:
                if runner.bits != "0"*(compiler.period-1)+"1" or runner.pops % compiler.period:
                    raise AssertionError("incorrect terminal trailer")
                runner.turn(final=True)
                return Result(runner.pops, marks[0], tuple(visits), tuple(counts), runner.pops-1)
            remaining //= 2
            t = runner.read(compiler, TIMER, phase)
            if t.count("!") != remaining or t.count("+") != live:
                raise AssertionError("wrong timer data")
            runner.sweep()
            if live == 1:
                if marks:
                    raise AssertionError("missed source mark")
                break
            live //= 2
    return Result(runner.pops, None, tuple(visits), tuple(counts), None)


def illustration(backend="auto"):
    """Replay just the terminal operation in a one-entry Queue installation.

    The full compiled header makes a direct space-time replay infeasible.
    This uses a separate seed with the same silent final instruction.
    """
    from research.compass_queue.overview.compass_queue import encode, header
    from research.forward.join.forward_join import observe, verify

    p = Program(("",))
    trial = observe(encode(p, "1", backend), 1, len(header(p)), 3)
    used = verify(p, "1", trial, backend)
    return used, trial.joint


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,")
    parser.add_argument("--word", default="10")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--passes", type=int, default=3)
    parser.add_argument("--native", choices=("avx512", "avx2", "scalar"))
    args = parser.parse_args()
    c = Compiler(Target(Program(tuple(args.rules.split(","))), args.mark))
    print("period", c.period, "input length", len(c.seed(args.word)))
    print(replay(c, args.word, args.passes))
    if args.native:
        print("separate terminal illustration", illustration(args.native))
