"""A positive three-input selector and an autonomous two-bit update on 60 rays."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor import state

PREFIX = "111011011000010100000100011"
PERIOD = "1111111100010101"
COPIES = (-12, -14, -16, -19, -23)


def install(a, b, c):
    if any(x not in (0, 1) for x in (a, b, c)):
        raise ValueError("expected three Boolean inputs")
    q = 460+int(a)+16*int(b)
    word = 0x31A0C4+0x112A*int(c)
    cells = PREFIX[::-1]+f"{word:022b}{q:09b}00"
    assert len(cells) == 60
    return Row(cells, -59, PERIOD, "0")


def frames(count):
    for k in range(count+1):
        yield 15+4*k, -17-2*k, 9


def replay(a, b, c, count, backend="auto"):
    if count < 0:
        raise ValueError("expected a nonnegative visit count")
    row = install(a, b, c)
    engine, words = sample(row, list(frames(count)), backend)
    return engine, tuple((int(w[8]), int(w[4]), state(w)) for w in words)


def main():
    p = ArgumentParser(description=__doc__)
    for s in "abc":
        p.add_argument(s, type=int, choices=(0, 1))
    p.add_argument("count", type=int)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    engine, visits = replay(args.a, args.b, args.c, args.count, args.backend)
    print(engine, "data", "".join(str(x) for x, _, _ in visits))
    print("control", "".join(str(y) for _, y, _ in visits))
    print("register", "".join(str(q) for _, _, q in visits))


if __name__ == "__main__":
    main()
