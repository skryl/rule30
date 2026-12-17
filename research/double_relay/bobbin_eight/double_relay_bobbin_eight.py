"""Eight-phase cyclic tag arithmetic, replayed one binary command at a time.

The moving Queue interpretation and raw Rule 30 samples are proved in Lean.
The replay computes source commands, with no simulation of the huge Queue
launch delays.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.rule30.rule30 import Program, binary


P, W, U, V = "10000000", "0100", "0010", "0001"


@dataclass(frozen=True)
class Table:
    a: int
    b: int
    c: int

    def __post_init__(self):
        if min(self.a, self.b, self.c) < 0:
            raise ValueError("negative appendant multiplicity")

    @property
    def program(self):
        return Program((W, U, P*self.a, P*self.c, "", V, P*self.b, ""))

    def step(self, n):
        if n < 0:
            raise ValueError("negative seed")
        m, bit = divmod(n, 2)
        return (self.b+self.c)*m+self.b if bit else self.a*m


GROW = Table(3, 2, 1)
COLLATZ = Table(1, 2, 1)
DRAIN = Table(1, 0, 3)


@dataclass(frozen=True)
class Event:
    start: int
    n: int
    pin: int
    bit: str
    reached: int
    result: int
    read_at: int | None


def choose(bits):
    """Find the unique positive seed at most 2^len(bits) for this GROW prefix."""
    n = v = power = 1
    for j, bit in enumerate(binary(bits)):
        if v % 2 != int(bit):
            n += 1 << j
            v += power
        power *= 3
        v = GROW.step(v)
    return n


def _check(observed, expected, step):
    if observed != expected:
        raise AssertionError((step, observed, expected))


def _write(program, phase, tape):
    before, after = program.states(tape, 1, phase)
    tail = before[1][1:]
    if not after[1].startswith(tail):
        raise AssertionError("changed older output")
    return after[1][len(tail):]


def reroute(m, b, d):
    """Two literal source steps. Only the first input bit matters."""
    if m < 0 or b not in ("0", "1") or d not in ("0", "1"):
        raise ValueError("expected nonnegative m and two binary characters")
    start = b+d+P*(3*m)
    _, _, final = GROW.program.states(start, 2, 6)
    _check(final, (0, P*(3*m+2*int(b))), "reroute")
    return final[1]


def _return(program, tape, m, pin, bit):
    """Consume the entire older output, then check the phase-zero write."""
    k = pin+2+24*m
    for j, (phase, tail) in enumerate(program.states(tape, 24*m)):
        if not tail:
            raise AssertionError("early exhaustion")
    _check((j, phase, tail), (24*m, 0, P*(2*int(bit))+W*(3*m)), k)
    _check((tail[0], _write(program, phase, tail)), (bit, W*int(bit)), k)
    return k


def replay(n, steps, table=GROW):
    """Execute actual tape rules. Compare each complete generation and pin."""
    if min(n, steps) < 0:
        raise ValueError("expected nonnegative seed and step count")
    program, tape, start = table.program, P*n, 0
    for _ in range(steps):
        if not tape:
            break
        n = len(tape)//8
        _check(tape, P*n, start)
        m, r = divmod(n, 2)
        end = start+16*n
        older = P*((table.b+table.c if r else table.a)*m)
        bonus = P*(table.b*r)
        for j, (phase, w) in enumerate(program.states(tape, 16*n)):
            t = start+j
            if not w and t < end:
                raise AssertionError(("early exhaustion", t))
            if j == 8*n:
                _check((phase, w), (0, W*n), t)
            if j == 12*n:
                _check((phase, w), (4*r, (U+V)*m+U*r), t)
            if t == end-2:
                _check((phase, w), (6, ("10" if r else "01")+older), t)
                bit = w[0]
                _check(_write(program, phase, w), bonus, t)
            if t == end-1:
                _check((phase, w), (7, str(1-r)+older+bonus), t)
        _check((j, phase, w), (16*n, 0, P*table.step(n)), end)
        read_at = _return(program, w, m, end-2, bit) if table == GROW else None
        yield Event(start, n, end-2, bit, end, len(w)//8, read_at)
        tape, start = w, end


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=1)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--prefix", help="generate this initial GROW decision word")
    tables = {"grow": GROW, "collatz": COLLATZ, "drain": DRAIN}
    parser.add_argument("--table", choices=tables, default="grow")
    args = parser.parse_args()
    n = args.n
    if args.prefix is not None:
        if args.table != "grow":
            parser.error("--prefix requires the grow table")
        n = choose(args.prefix)
    print("seed", n)
    print("start n pin bit reached result read_at")
    for event in replay(n, args.steps, tables[args.table]):
        print(event.start, event.n, event.pin, event.bit, event.reached, event.result,
              "-" if event.read_at is None else event.read_at)


if __name__ == "__main__":
    main()
