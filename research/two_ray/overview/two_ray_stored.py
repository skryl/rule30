"""Replay a two-counter machine whose finite table lives on the Rule 30 orbit.

Only the record generator and the independent checker see the input. The
observer receives the current marker phase and a chronological probe.
The column backend scales exponentially in the record width. Use small
instances for physical replay, or encode larger records without replay.
"""
import argparse

from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State, advance, code, validate
from research.two_ray.overview.two_ray_columns import Reader, distance, phase, word
from research.two_ray.overview.two_ray_stream import sweep


def program(table):
    """ROM.bits, truncated just before the active one-hot label."""
    m = len(table)-1
    out = [0]*m+[1]
    for op, *jumps in table:
        out.extend((op == "halt", op.startswith("dec"), op.endswith("X")))
        for target in (jumps[0] if jumps else 0, jumps[-1] if jumps else 0):
            out.extend(j == target for j in range(m))
    return tuple(map(int, out))


def decode(bits):
    m = bits.index(1)
    if len(bits) != m+1+(3+2*m)*(m+1):
        raise ValueError("truncated or overlong ROM")

    def label(field):
        return field.index(1) if 1 in field else m

    table = []
    for i in range(m+1):
        j = m+1+i*(3+2*m)
        stop, dec, x = bits[j:j+3]
        a, b = label(bits[j+3:j+3+m]), label(bits[j+3+m:j+3+2*m])
        axis = "X" if x else "Y"
        table.append(("halt",) if stop else
                     ("dec"+axis, a, b) if dec else ("inc"+axis, a))
    return tuple(table)


def encode(table, state):
    validate(table, state)
    record = code(table, state)
    return record[:7]+program(table)+record[7:]


def install(record):
    """Materialize a finite input patch between two blank tails."""
    a = phase(record)
    width = 2*a+1
    bits = advance(1, a, (1 << width)-1)
    return Row(format(bits, f"0{width}b"), 14-2*a)


def observe(t, read):
    """Read the self-delimiting ROM anew at every instruction date."""
    while True:
        head = [read(t, distance(i)) for i in range(7)]
        rom = []
        while True:
            if 7+len(rom) >= 2*t:
                raise ValueError("missing size field")
            rom.append(read(t, distance(7+len(rom))))
            if rom[-1]:
                break
        m = len(rom)-1
        for _ in range((3+2*m)*(m+1)):
            rom.append(read(t, distance(7+len(rom))))
        table = decode(rom)
        start = 7+len(rom)
        head.extend(read(t, distance(start+j)) for j in range(m+3))
        pc = head[7:7+m+1].index(1)
        if head[6]:
            yield t, table, pc, None
            return
        zero = read(t+14, 9)
        yield t, table, pc, zero
        t = sweep(table, head, zero, t, read, rom=rom)


def replay(table, state, steps, read=None):
    """Check the whole record against an independent source run at each visit."""
    if steps < 0:
        raise ValueError("negative steps")
    if read is None:
        read = Reader()
    start = phase(encode(table, state))
    for i, (t, live, pc, zero) in enumerate(observe(start, read)):
        expected = encode(table, state)
        if live != tuple(table) or pc != state.pc or word(t, len(expected)) != expected:
            raise AssertionError(("record", i, t, live, pc, state))
        branch = int(not (expected[1] if expected[3] else expected[4]))
        if zero != (None if expected[6] else branch):
            raise AssertionError(("branch", i, pc))
        yield t, state, zero
        if i == steps or zero is None:
            return
        state = state.step(table)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axis", choices=("X", "Y"), default="X")
    args = parser.parse_args()
    reader = Reader()
    drain = (("dec"+args.axis, 0, 1), ("halt",))
    for time, s, result in replay(drain, State(0, 1, 1), 3, reader):
        print(time, s, result, reader.reads)
