"""Apply any Boolean table to the address and first record of an actual write."""

from argparse import ArgumentParser
from typing import NamedTuple
from research.coupler.stripe_select.coupler_stripe_select import word
from research.coupler.stripe_select.coupler_stripe_select_code import inverse
from research.coupler.stripe_select.coupler_stripe_select_return import Put, build
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# At nominal time minus eight. Table bit index is 2*command + first record.
PATTERNS = (426, 2128, 522, 847, 1166, 55785, 3449, 855, 854, 3448, 55784, 1167, 846, 523, 2129, 427)


class Combine(NamedTuple):
    put: Put
    table: int
    delay: int = 64


def advance(v, ticks):
    for _ in range(ticks):
        v ^= (v >> 1) | (v >> 2)
    return v


def prior(z, i, source, width, ticks):
    target = z | (advance(source, ticks) << i)
    return inverse(target, i+width, ticks)


def receiver(z, i, table, d):
    """Backsolve the receiver and lower tape without the incoming pair."""
    if not 0 <= table < 16 or d < 64 or d % 64:
        raise ValueError("invalid Boolean table or delay")
    pattern = PATTERNS[table]
    baseline = advance(pattern | (38 << 16), 8) % 1024
    z = prior(z, i, baseline, 10, 4) % (1 << i)
    stage = prior(z, i, pattern, 16, 8)
    return inverse(stage, i+16, d-8), i+2*d


def prepare(program):
    z, i = 0, 1
    for op in reversed(program):
        if isinstance(op, Combine):
            z, i = receiver(z, i, op.table, op.delay)
            op = op.put
        z, i = build(z, i, op)
    return word(z, i)


def gate(table, c, a):
    return (table >> (2*c+a)) & 1


def raw(table, c, a, d=64, tail="", backend="auto"):
    if c not in (0, 1) or a not in (0, 1) or set(tail)-{"0", "1"}:
        raise ValueError("binary input required")
    z, length = receiver(0, 0, table, d)
    tape = word(z, length)
    x = Row(tape+f"{c}1{a}{a}0"+tail)
    engine, frames = sample(x, [(d+k, d+k, 2) for k in range(5)], backend)
    if frames[-1] != f"{gate(table, c, a)}1":
        raise AssertionError(frames)
    return engine, tape, tuple(frames)


def replay(program, b, backend="auto", tail=""):
    if not program or b not in (0, 1) or set(tail)-{"0", "1"}:
        raise ValueError("nonempty program, binary address and tail required")
    tape = prepare(program)
    row = Row(tape+str(int(b))+"1"+tail)
    t, j, windows, expected = 0, len(tape), [], []
    for op in program:
        r = op.put if isinstance(op, Combine) else op
        t += r.delay
        j -= 2*r.delay
        a, h = r.p ^ b, r.q ^ (1-b)
        b = (r.p if b else r.q) ^ r.fresh
        windows.append((t, j+t, 7))
        expected.append(f"{b}1{a}{a}0{h}{h}")
        if isinstance(op, Combine):
            t += op.delay+4
            j -= 2*op.delay
            b = gate(op.table, b, a)
            windows.append((t, j+t, 2))
            expected.append(f"{b}1")
    engine, values = sample(row, windows, backend)
    if list(values) != expected or j != 1:
        raise AssertionError((values, expected, j))
    return engine, t, tuple(values)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for table in range(16):
        responses = []
        for c in range(2):
            for a in range(2):
                program = [Combine(Put(a, 1-c), table), Put(0, 0)]
                engine, t, frames = replay(program, 0, args.backend)
                responses.append(frames[-1][2])
        print(f"{engine}  table {table:2}  tick {t}  first records {''.join(responses)}")


if __name__ == "__main__":
    main()
