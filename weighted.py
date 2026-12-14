"""Replay signed counts and two equality tests on exact Rule 30 light cones."""
import argparse
import json

from relay import evolve, expand, machines, packed
from rule30 import Row
from wire import A as SHORT, B as BLANK

TRIT = machines()["trit"]
A, B, M = TRIT.commands.values()
OPS = {
    "A": (*A, (0, 0, 0)),
    "B": (*B, (0, 0, 0)),
    "M": (*M, (0, 0, 0)),
    "P": ("BBAABBBABABBABABAAA", B[1], (0, 0, 1)),
    "N": ("BBBBABABBAAABBBAAAA", A[1], (0, -1, 0)),
}
MACRO = {"+": "BP", "-": "NA", ".": "AA"}
SELECT = {"+": "AA", "-": "BA", ".": "AB"}
REVERSE = str.maketrans("+-", "-+")


def reference(program, state=1):
    """Logical specification. Never used in geometry, encoding or evolution."""
    total = 0
    for op in program:
        _, outputs, weights = OPS[op]
        total += weights[state]
        state = outputs[state]
    return state, total


def signs(word):
    return "".join(MACRO[c] for c in word)


def product(first, second):
    """Multiply two signed counts using copies, swaps and timed commands."""
    body = signs(second)+"B"+signs(second.translate(REVERSE))+"B"
    return "".join(SELECT[c]+body+SELECT[c][::-1] for c in first)


def encoded(program, site, state, right="0"):
    # A space is one short padding command. Its left tail repeats forever.
    packets = "".join(BLANK if c == " " else expand(OPS[c][0]) for c in reversed(program))
    return Row(packets+TRIT.states[state], site-len(packets), BLANK[::-1], right)


def samples(row, windows):
    """Read each (tick, site, width) from a single evolution, without wraparound."""
    left = min(site-t for t, site, _ in windows)
    stop = max(site+w+t for t, site, w in windows)
    x = packed("".join(str(row[i]) for i in range(left, stop)))
    clock = 0
    for t, site, w in windows:
        if t < clock:
            raise ValueError("sample ticks must be nondecreasing")
        x = evolve(x, t-clock)
        start = site-left-t
        yield f"{(x >> start) & ((1 << w)-1):0{w}b}"[::-1]
        clock = t


def decode(bits):
    """First mismatch with the far-left padding identifies the trit and signed count."""
    n = (len(bits)-16)//40
    offset = next(i for i, c in enumerate(bits) if c != BLANK[i%20])
    d, phase = divmod(offset, 20)
    state = (8, 14, 1).index(phase)
    if bits[20*d:20*d+16] != TRIT.states[state]:
        raise ValueError("damaged register")
    return state, d-n


def read(program, state=1, right="0"):
    n = len(program)
    row = encoded(program, 118*n, state, right)
    bits, = samples(row, [(228*n, -20*n, 40*n+16)])
    return decode(bits)


def probes(word, right="0"):
    """Linear-size compiler. Sites and times depend only on input length."""
    m = len(word)
    program = signs(word)+" "*(2*m)+signs(word.translate(REVERSE))*2
    row = encoded(program, 228*m, 1, right)
    return "".join(samples(row, [(444*m, 14, 1), (1332*m, 14-456*m, 1)]))


def square(word, right="0"):
    """Quadratic-size compiler. Read a single fixed site at a scheduled tick."""
    m = len(word)
    n = m*(4*m+6)
    row = encoded(product(word, word), 110*n+8*m*m, 1, right)
    return next(samples(row, [(216*n+12*m*m, 14, 1)]))


def phase(program, state=1, right="0", left="0"):
    """Wait for the first high sample of the clock marker, then read two bits."""
    block = "1001"+SHORT*2+encoded(program, 0, state).data
    row = Row(block, 0, left, right)
    checks = [(t, t, 10) for t in range(0, 228*len(program)+25, 12)]
    for (tick, site, _), raw in zip(checks, samples(row, checks)):
        if raw[9] == "1":
            return dict(tick=tick, site=site, nand=int(raw[0]), parity=int(raw[1]))
    raise ValueError("no clock marker")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["packets", "counter", "probes", "square", "phase"])
    parser.add_argument("word", help="ABMPN for packets or phase, +-. for signs")
    parser.add_argument("--state", type=int, choices=range(3), default=1)
    parser.add_argument("--right", default="0")
    args = parser.parse_args()
    if args.mode in ("packets", "phase"):
        if not set(args.word) <= OPS.keys():
            parser.error("unknown command")
        program = args.word
    else:
        if not set(args.word) <= MACRO.keys() or args.state != 1:
            parser.error("sign words use +, - and . starting in state 1")
        program = signs(args.word)
    if args.mode == "phase":
        result = phase(program, args.state, args.right)
    elif args.mode in ("packets", "counter"):
        q, h = read(program, args.state, args.right)
        result = dict(tick=228*len(program), site=20*h, trit=q, count=h)
    else:
        output = (probes if args.mode == "probes" else square)(args.word, args.right)
        result = dict(samples=output, equal="1" not in output)
    print(json.dumps(result))
