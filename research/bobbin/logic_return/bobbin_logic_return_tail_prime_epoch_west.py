"""Send a generated Boolean result to a western register on one Rule 30 row.

The inverse receiver is compiled from a *zero* value at its endpoint.
The source's formula inputs never enter that computation. Full replays
include the proven period-28 exterior. Short replays keep the full cone
of every requested observation and clip the unused inverse prefix.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from subprocess import run

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_release as indexed
from research.general.orbits.orbits import EXE, cone, sample
from research.general.register import register
from research.general.rule30.rule30 import Row

PRELOAD = EXE.with_name("preload_fast")
CLOCK = "200212221212222021212212122121221202021222201221"
STOCK = register.BACKGROUND[0] + register.BACKGROUND[:0:-1]


def pulse(count):
    """Include the first low-marker trit, accounting for the two-tick shift."""
    if count < 0:
        raise ValueError("expected a nonnegative clock count")
    return (CLOCK*(count+8) + CLOCK[:41] + "0")[2:].translate(str.maketrans("012", "021"))


@lru_cache(maxsize=4)
def inverse(count, target, backend):
    if not PRELOAD.is_file() or backend == "python":
        raise ValueError("build preload_fast for inverse history")
    if not target or target[-1] != "0":
        raise ValueError("the endpoint must start low")
    drive = pulse(count)
    output = run([PRELOAD, backend], input=f"{len(drive)} {drive} {target}\n",
                 text=True, capture_output=True, check=True)
    engine, raw = output.stdout.splitlines()
    if len(raw) != len(target):
        raise AssertionError("incomplete western inverse")
    return engine, raw


@dataclass(frozen=True)
class Source:
    count: int
    tape: str

    @property
    def tick(self):
        return 48*self.count+424

    def place(self, goal, j, width, west, backend):
        if not EXE.is_file():
            raise ValueError("build orbit_fast for the physical replay")
        target = cone(goal, j+1-width, j+1)
        engine, receiver = inverse(self.count, target, backend)
        return engine, Row(receiver+self.tape, j+1-2*self.tick-width, west)


def source(formula, values):
    src = indexed.install(indexed.tally.compile_terms(()), formula, values, 0)
    return Source(src.base//4, src.row.data[-(src.wall+559):])


def reference(formula, values):
    """Independent check only, always after the physical run."""
    program = indexed.release.combine(indexed.tally.compile_terms(()), formula)
    _, bit, _ = indexed.tally.weight.execute(program.opcodes(values))
    return bit


def gates(formula, values, a, program, backend="auto", *, full=False):
    if a not in (0, 1) or set(program)-set("0123456789abcdef"):
        raise ValueError("expected one operand and hexadecimal gates")
    pulses = "".join(register.INSTRUCTIONS[int(c, 16)] for c in program)
    z = source(formula, values)
    goal = register.drive(pulses, register.fields(f"{a}0"))
    width = 8+26*z.tick+28*len(pulses) if full else 8+2*len(pulses)
    engine, x = z.place(goal, 8, width, STOCK if full else "0", backend)
    points = [(z.tick+t, 1-z.tick-t, 8) for t in range(len(pulses)+1)]
    read, fields = sample(x, points, backend)
    if engine != read:
        raise AssertionError("backend mismatch")
    b = reference(formula, values)
    mask = register.WORDS[a+2*b]
    out = []
    for field, digit in zip(fields, pulses+"0", strict=True):
        if field != f"{mask:08b}"[::-1]:
            raise AssertionError((field, mask, len(out)))
        out.append(mask)
        mask = register.transition(mask, int(digit))
    result = []
    i = 0
    for c in program:
        i += len(register.INSTRUCTIONS[int(c, 16)])
        result.append(out[i] >> 7)
    return engine, z.tick, b, result


# The first three period-28 wake addresses, checked on the sampled seed.
WAKE = (30, 118, 214124)


@lru_cache(maxsize=4)
def wake_rows(level, backend):
    """Find phase representatives using measured returns of the seed."""
    if level not in range(len(WAKE)):
        raise ValueError("listed levels are 0, 1, 2")
    if not EXE.is_file() or backend == "python":
        raise ValueError("build orbit_fast for the physical replay")
    seed = Row("0", 1, STOCK)
    t = 4096 if level < 2 else 524288
    n = WAKE[level]
    visits = [(t+4*i, -t-4*i, n+1) for i in range(2**(level+1)+1)]
    _, words = sample(seed, visits, backend)
    for k in range(level+1):
        first = next(i for i, (a, b) in enumerate(zip(words[0], words[1 << k])) if a != b)
        if first != WAKE[k]:
            raise AssertionError(("first difference", first, WAKE[k]))
    if words[0] != words[-1]:
        raise AssertionError("seed prefix has not settled")
    return {tuple(int(row[j]) for j in WAKE[:level+1]): row for row in words[:-1]}


def wake(formula, values, lower, backend="auto", *, full=False):
    """Load the lower digits and allow a generated result to enter above them."""
    digits = tuple(map(int, lower))
    k = len(digits)
    rows = wake_rows(k, backend)
    base = rows[digits+(0,)]
    j = WAKE[k]
    goal = Row(base[1:], 1, STOCK)
    z = source(formula, values)
    width = j+26*z.tick if full else j+1+8*2**(k+1)
    engine, x = z.place(goal, j, width, STOCK if full else "0", backend)
    beats = 2**(k+1)
    windows = [(z.tick+4*q, -z.tick-4*q, j+1) for q in range(beats+1)]
    read, observed = sample(x, windows, backend)
    b = reference(formula, values)
    if read != engine or observed[0] != base[:-1]+str(b) or observed[-1] != observed[0]:
        raise AssertionError("wake load mismatch")
    words = [tuple(int(row[i]) for i in WAKE[:k+1]) for row in observed]
    if any(rows[w] != row for row, w in zip(observed, words)):
        raise AssertionError("unrecognized wake phase")
    return engine, z.tick, b, words


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--program", default="76e8a")
    parser.add_argument("--wake", choices=("", "0", "1", "00", "01", "10", "11"))
    parser.add_argument("--backend", default="auto", choices=("auto", "avx2", "avx512"))
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    for b in (0, 1):
        if args.wake is not None:
            print(wake("x", {"x": b}, args.wake, args.backend, full=args.full))
        else:
            for a in (0, 1):
                print(a, gates("x", {"x": b}, a, args.program, args.backend, full=args.full))


if __name__ == "__main__":
    main()
