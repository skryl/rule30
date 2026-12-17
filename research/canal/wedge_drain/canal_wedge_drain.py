"""Independent step-by-step trace of the four-field Drain family."""
from itertools import product

from research.canal.wedge.canal_wedge import IDLE
from research.general.rule30.rule30 import binary


def labels():
    return map("".join, product("01", repeat=4))


CODES = (("010101", "100100"), ("0101011000", "1010010000"),
         ("011000", "100100"), ("100100", "010101"))


def source(n, label):
    if n < 0 or len(binary(label)) != 4:
        raise ValueError("expected nonnegative index and four input bits")
    return "".join(pair[int(x)] for pair, x in zip(CODES, label)) + "10"*(2*n+3) + "0"


def pop(state):
    phase, tape = state
    if not tape:
        return state
    addition = ("10", "0")[phase] if tape[0] == "1" else ""
    return 1-phase, tape[1:] + addition


def contact(generated):
    return "".join(generated[i] for i in (11, 9, 6, 0))


def trace(n, label):
    """Read a complete original word, then continue to first empty or repeat."""
    tape = source(n, label)
    state = (0, tape)
    for step in range(len(tape)):
        before = state[1]
        state = pop(state)
        if step >= 28 and step % 2 == 0 and step < len(tape)-1:
            if before[:2] != "10" or state[1] != before[1:]+"10":
                raise AssertionError("lost a productive write")
    phase, generated = state
    if phase != 1 or len(generated) != 14+4*n+6 or generated[14:] != "10"*(2*n+3):
        raise AssertionError("wrong fields at contact")
    word = contact(generated)
    seen = {}
    step = len(tape)
    while state[1] and state not in seen:
        seen[state] = step
        state = pop(state)
        step += 1
    period = step - seen.get(state, step)
    if (word == IDLE) != bool(period):
        raise AssertionError("wrong classification")
    return generated, word, step, period


if __name__ == "__main__":
    for tag in labels():
        print(tag, *trace(0, tag))
