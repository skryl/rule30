"""Compile threshold and program literals to the 39-tick five-state clock.

Formulas are tuples ('zero',), ('atom', name), ('neg', f), ('both', f, g).
A script contains integer constants and ('ask', name) pins. Script generation
and its length are independent of the truth values assigned to the pins.
"""
from argparse import ArgumentParser

# Adjacent entries are inverse cycles. The order is a, ai, b, bi, c, ci.
CYCLES = (
    (1, 2, 3, 4, 0), (4, 0, 1, 2, 3),
    (2, 4, 1, 0, 3), (3, 2, 0, 4, 1),
    (3, 2, 4, 1, 0), (4, 3, 1, 0, 2),
)
PAIR = ((5, 3), (3, 5), (4, 1), (1, 4), (2, 0), (0, 2))
FIXED = ("00", "000", "00101", "01010000", "101", "01010")
TEST = (
    ("000X0X0X0X", "XX"), ("000XX", "0X0X0X0X"),
    ("00X0X", "0X0X0X01X1"), ("0X0X0000XX", "01010X0X"),
    ("X0XXX", "0X0X0101"), ("0X0X0", "1XXXX1"),
)


def parts(f, cycle, negative):
    """Return four calls in chronological order, then the fixed suffix."""
    if f[0] == "both":
        a, b = PAIR[cycle ^ negative]
        calls = ((f[1], a, False), (f[2], b, False),
                 (f[1], a ^ 1, False), (f[2], b ^ 1, False))
    elif f[0] == "neg":
        return ((f[1], cycle, not negative),), ""
    elif f[0] == "atom":
        return (), TEST[cycle][negative]
    elif f[0] == "zero":
        calls = ()
    else:
        raise ValueError(f"unknown formula operation {f[0]!r}")
    return calls, FIXED[cycle] if negative else ""


def script(f, cycle=0, negative=False):
    """Stream the unvalued command pins with stack space linear in depth."""
    calls, suffix = parts(f, cycle, negative)
    for args in calls:
        yield from script(*args)
    for c in suffix:
        yield ("ask", f[1]) if c == "X" else int(c)


def compile(f, wanted=True):
    """The first cell is a free request for the true or false answer."""
    if wanted not in (0, 1):
        raise ValueError("expected a Boolean request")
    yield int(wanted)
    yield from script(f)


def count(f):
    """Count commands, including the request, without expanding the program."""
    lengths = {}

    def size(g, c, n):
        key = id(g), c, n
        if key not in lengths:
            children, data = parts(g, c, n)
            lengths[key] = len(data) + sum(size(*args) for args in children)
        return lengths[key]

    return 1 + size(f, 0, False)


def commands(f, read, wanted=True):
    for pin in compile(f, wanted):
        yield int(read(pin[1])) if isinstance(pin, tuple) else pin


def deadline(f):
    return 13*((3*count(f)+106)*2049)+4


if __name__ == "__main__":
    from research.two_feedback.five import two_feedback_five as five

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--negative", action="store_true", help="request the false case")
    parser.add_argument("--flip", action="store_true", help="invert the request after loading")
    args = parser.parse_args()
    if args.x < 0 or args.y < 0:
        parser.error("expected two natural numbers")
    # DECJZ X leads to DECJZ Y on success. Only a failed Y debit halts.
    formula = ("both", ("atom", "X positive"), ("neg", ("atom", "Y positive")))
    flags = {"X positive": args.x > 0, "Y positive": args.y > 0}
    word = tuple(commands(formula, flags.__getitem__, not args.negative))
    report = five.replay(word, edit=0 if args.flip else None)
    print(f"{len(word)} commands, register {report.states[0]} -> {report.states[-1]}")
    print(f"compact detector date {report.date}, hits {report.hits}")
    print(f"uniform detector date {deadline(formula)}")
