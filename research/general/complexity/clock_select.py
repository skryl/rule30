"""A population test selects an operation in a running register bank."""

from argparse import ArgumentParser
from itertools import product

from research.coupler.stripe_select import (
    coupler_stripe_select_bank_vote_east_ruler_program_drive_return_selector as selector,
)
from research.general.lamp_stop import carrier29_rim_duet_checker as checker
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def block(n):
    if n < 0:
        raise ValueError("negative length")
    return (n+1009)//1024


def loops(n):
    return 242+12383*block(n)


def pad(word):
    n = len(binary(word))
    return "111111"+word+"0"*(14+1024*block(n)-n)


def board(word, p, q, a, b, e):
    if any(bit not in (0, 1) for bit in (p, q, a, b, e)):
        raise ValueError("bit required")
    x = checker.board(pad(word), 0, 0)
    y = selector.panel(p, q, a, b, e)
    # Use only one simultaneous local step of the small, independent panel.
    data = "".join(str(y[i] ^ (y[i+1] | y[i+2])) for i in range(-35, -1))
    return Row(data+x.data[2:], -2054, "0", x.right)


def schedule(n):
    """Every control, every reply and three final windows, by length only."""
    m = loops(n)
    for i in range(m+1):
        t = 8192*i+128
        yield t, t-2035, 1
        if i < m:
            t = 8192*i+2239
            yield t, t-2052, 1
    for j in range(3):
        t = 8192*m+448+j
        yield t, t-2052, 5-2*j


def replay(word, p, q, a, b, e, backend="auto"):
    x = board(word, p, q, a, b, e)
    windows = list(schedule(len(word)))
    engine, raw = sample(x, windows, backend)
    # These values are used only to check the replay.
    c = int(p == q)
    r = e ^ (a if c else b)
    z = int("1" not in word)
    if raw[:-3] != [str(c), str(r)]*loops(len(word))+[str(c)]:
        raise AssertionError("an earlier control or reply changed")
    if int(raw[-3][-1]) != (a ^ (c if z else 1)):
        raise AssertionError("incorrect selected operation")
    if (p, q) == (0, 1):
        expected = [
            f"{1^b^e}{b^(a&z)}1{z}{a^(1-z)}",
            f"{b^e}{1^b^(a&z)}{a&(1-z)}",
            f"{1^e^(a&(z|b))}",
        ]
        if raw[-3:] != expected:
            raise AssertionError((word, p, q, a, b, e, raw[-3:], expected))
    return engine, len(windows), raw[-3:]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=["auto", "avx2", "avx512"], default="auto")
    args = parser.parse_args()
    for w, u, v, d in product(("0"*14, "1"+"0"*13), range(2), range(2), range(2)):
        print(w, u, v, d, replay(w, 0, 1, u, v, d, args.backend), flush=True)
