"""Check a same-shape Stem pair with one different raw table cell."""
from argparse import ArgumentParser

from research.general.rule30.rule30 import Program
from research.watch_head_canal.lane.watch_head_canal_lane import hop
from research.watch_head_canal.sprout.watch_head_canal_sprout_strip import upper


def field(k):
    """Moving header starting at q+44. The read tick follows one update."""
    if k < 0:
        raise ValueError("negative extent")
    read = 1 | sum(1 << (2*i+1) for i in range(k+2))
    initial = hop(read)
    if hop(initial) != read:
        raise AssertionError("header is not period two")
    return initial


def program(p, m, bit):
    return Program(("", "1"+"01"*p, "010"+str(bit)+"0"*(4*m+1), ""))


def header(a, k):
    return upper(f"{a}01") % (1 << 44) | field(k) << 44


def first(prog, word, limit):
    for step, (phase, tape) in enumerate(prog.states(word, limit)):
        if not tape:
            return "empty", step
        if phase == 3 and tape[0] == "1":
            return "mark", step
    raise AssertionError("expired source bound")


def check(p, m, a=0, ticks=64):
    """Compare the upper rays. All lower sites use the same Sprout preparation."""
    if min(p, m, ticks) < 0 or a not in (0, 1):
        raise ValueError("invalid parameter")
    left, right = header(a, p), header(a, p+1)
    pin = 44+2*p+5
    if left ^ right != 7 << (pin-2) or hop(left) ^ hop(right) != 1 << pin:
        raise AssertionError("program bit disagreement")
    outcomes = []
    for u, x in enumerate((left, right)):
        table = program(p, m, u)
        raw = "".join(table.rules)
        if hop(x) >> 45 != int(raw[::-1], 2):
            raise AssertionError("raw table mismatch")
        outcomes.append(first(table, f"{a}01", 4*m+11))
    for t in range(ticks):
        if left ^ right != (7 << (pin-2) if not t % 2 else 1 << pin):
            raise AssertionError("moving discrepancy escaped")
        left, right = hop(left), hop(right)
    return tuple(outcomes)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("--prefix", type=int)
    args = parser.parse_args()
    p = args.m if args.prefix is None else args.prefix
    print("Shape", [0, 2*p+1, 4*args.m+5, 0])
    print("Read at tick one on site q +", 50+2*p)
    print("Outcomes", check(p, args.m))
