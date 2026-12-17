"""The full transformation monoid on five eight-cell Rule 30 packets.

Nine primitive maps cost two turns each. All 3125 endomorphisms are
available at layer five, including identity and the constant maps.
"""
from functools import cache
from itertools import product

from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS

CODES = (136046, 140453, 170973, 495631, 498265, 434273, 455382, 225575, 137319)
MAPS = ((0, 4, 3, 2, 1), (2, 3, 4, 0, 1), (4, 3, 0, 1, 2),
        (3, 4, 0, 1, 2), (2, 2, 1, 3, 0), (4, 0, 4, 1, 2),
        (1, 3, 2, 3, 4), (1, 2, 2, 4, 3), (1, 3, 0, 0, 4))


def layers():
    """One representative per map at each exact duration."""
    layer = {tuple(range(5)): ()}
    yield layer
    for _ in range(5):
        dest = {}
        for table, prefix in layer.items():
            for k, act in enumerate(MAPS):
                dest.setdefault(tuple(act[i] for i in table), prefix+(k,))
        layer = dest
        yield layer


@cache
def library():
    return list(layers())[-1]


def compile_map(table):
    try:
        return library()[tuple(table)]
    except KeyError as exc:
        raise ValueError("expected five outputs in 0 through 4") from exc


def codes(program):
    for k in program:
        yield CODES[k]
        yield CODES[1]


def execute(program, state):
    if state not in range(5):
        raise ValueError("expected state 0 through 4")
    bits = PACKETS[state]
    for k in program:
        for q in (CODES[k], CODES[1]):
            bits = _evolve((bits << 19) | q, 13)
        bits &= 255
    return PACKETS.index(bits)


def chunks():
    """25 programs per 400-bit word. Table order uses state zero first."""
    data = []
    for table in product(range(5), repeat=5):
        p = compile_map(table)
        data.append(sum(k*9**i for i, k in enumerate(p)))
    return tuple(sum(x << (16*j) for j, x in enumerate(data[i:i+25]))
                 for i in range(0, len(data), 25))


def latch(last, bit):
    """First word for a path test. The second word is always 140453."""
    return (61660 if last else 26602) + (int(bit) << 18)


def tests(clauses):
    for clause in clauses:
        if not clause:
            raise ValueError("expected a nonempty clause")
        for i, bit in enumerate(clause):
            if bit not in (0, 1):
                raise ValueError("expected a Boolean literal")
            yield latch(i+1 == len(clause), bit)


def physical(opcodes, s, *, flip=None):
    """Replay one cone, with one 26-tick pair per input opcode.

    The final guard can use a shorter length after a finite exclusion
    check. Sample the exact command word before a possible high-bit flip.
    """
    from research.two_feedback.five.two_feedback_five import SEAL, DETECTOR, Trace
    from research.two_feedback.overview.two_feedback_compile import compact
    from research.general.rule30.rule30 import Row

    opcodes = tuple(opcodes)
    if s not in range(5) or (flip is not None and flip not in range(len(opcodes))):
        raise ValueError("invalid initial state or edit")
    pairs = tuple(x for q in opcodes for x in (q, 140453))
    program = pairs+SEAL+(280326,)*41
    n = len(program)
    delay = 8*((7*n+47)//48)
    while True:
        tape = compact(program, delay, 1)
        if tape is not None:
            break
        if delay >= 2048*n:
            raise AssertionError("exhausted padding")
        delay = min(2*delay, 2048*n)
    turns = n+delay
    row = Row(tape+f"{PACKETS[s]:08b}"[::-1], -66*turns, "10")
    date = 13*turns+4
    end = date+23
    lo, hi = -64-end, 72+end
    raw = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    states, seen, hits = [], [], []
    for tick in range(end+1):
        if tick <= 26*len(opcodes) and tick % 26 == 0:
            k = tick//26
            pos = 6*turns-12*k-lo-tick
            states.append(PACKETS.index((raw >> pos) & 255))
            if k < len(opcodes):
                seen.append((raw >> (pos-19)) & 524287)
                if k == flip:
                    raw ^= 1 << (pos-1)
        if raw >> (-64-lo-tick) & ((1 << 137)-1) == DETECTOR:
            hits.append(tick)
        raw ^= (raw >> 1) | (raw >> 2)
    return Trace(tuple(states), tuple(seen), tuple(hits), date)


def replay(tables, s):
    return physical((CODES[k] for f in tables for k in compile_map(f)), s)


if __name__ == "__main__":
    print("Exact layer counts", [len(layer) for layer in layers()])
    word = tuple(tests(((1, 0), (1, 1, 1), (0,))))
    for k in (None, 3):
        r = physical(word, 4, flip=k)
        print(f"edit {k}, states {r.states}, alarm date {r.date}, hits {r.hits}")
