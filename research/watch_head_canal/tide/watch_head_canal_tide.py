"""Check Tide's raw inputs, source passes and contact arithmetic.

These instances have a common astronomical receiver deadline per
length. Full Rule 30 trajectories are certified by the Lean proof.
"""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import binary
from research.general.sparse_tag.sparse_tag import PROGRAM, write, U, D

PERIOD = 1 << len("".join(PROGRAM.rules))


def raw(prefix, n, unequal):
    if n < 0:
        raise ValueError("expected a nonnegative arm parameter")
    neutral = "".join(bit+"01"+"0"*11 for bit in binary(prefix))
    k = n+1
    arms = "U"*(3*k)+"D"+"U"*k if unequal else "U"*(2*k)+"D"+"U"*(2*k)
    return neutral+write(arms+"E")


def target(n):
    """Return the full passes, active commands after loading and generated tape."""
    if n < 0:
        raise ValueError("expected a nonnegative arm parameter")
    odd = n+1
    rounds = 0
    while not odd % 2:
        odd //= 2
        rounds += 1
    half = odd // 2
    elapsed = 56*(n-2*half)+14*rounds+42*odd+17
    payload = "1000"+U*((3*half+1)//2)+D+U*((half+1)//2)
    return rounds, elapsed, payload


def check(prefix, n):
    pos, neg = (raw(prefix, n, b) for b in (True, False))
    length = len(pos)
    depth, after, payload = target(n)
    index = length+after
    contacts = []
    for w in (pos, neg):
        marks = []
        current = ""
        for i, (phase, current) in enumerate(PROGRAM.states(w, index)):
            if phase == 3 and current.startswith("1"):
                marks.append(i)
        if not current:
            raise AssertionError("unexpected exhaustion")
        if w == pos:
            if marks != [index] or current != payload:
                raise AssertionError("wrong first marked command or generated tape")
        elif marks:
            raise AssertionError("negative mark")
        contacts.append(launch(0, w))
    age = launch(3*index, payload)-contacts[0]
    k = 42*len(prefix)+84*(n+1)+4
    if (contacts[1]+age) % (1 << (k+6)) != 1 << k:
        raise AssertionError("negative moving parse residue")
    tick = age*PERIOD
    deadline = length+7*length*(1+length.bit_length())
    exponent = 24*(deadline+length+3)+65
    if not 0 < tick.bit_length() <= exponent:
        raise AssertionError("missed the release window")
    return length, depth, index, payload, tick, exponent


def batch(prefix, depth):
    """At one length vary the number of complete halving passes."""
    if depth < 0:
        raise ValueError("expected a nonnegative depth")
    for d in range(depth+1):
        p = prefix+"0"*(4*((1 << depth)-(1 << d)))
        yield check(p, (1 << d)-1)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prefix")
    parser.add_argument("depth", type=int)
    args = parser.parse_args()
    for size, d, k, payload, tick, exp in batch(args.prefix, args.depth):
        print(size, "bits", d, "full halvings, command", k, "tape", payload,
              "contact bits", tick.bit_length(), "release exponent", exp)
