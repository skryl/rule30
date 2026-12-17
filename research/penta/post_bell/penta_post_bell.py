"""Exhaust fixed-size bells on small literal Queue inputs.

A bell is a transition table indexed by 2*state+sample. Each entry
is 2*new_state+alarm. The initial state can be called zero by renaming.
"""

from argparse import ArgumentParser
from itertools import product

from research.compass_queue.overview.compass_queue import header
from research.penta.post.penta_post import seed, trace
from research.general.rule30.rule30 import Program


def payloads(n):
    if n < 1:
        raise ValueError("positive input length required")
    tag = header(Program(("1",)))
    start = n+len(tag)+1
    logs = {}
    for i in range(1 << n):
        x = format(i, f"0{n}b")
        logs[x] = trace(seed(x, tag), start+n-1)
    if len({q[:start] for q in logs.values()}) != 1:
        raise AssertionError("unexpected variation before the payload")
    if len({q[start:] for q in logs.values()}) != len(logs):
        raise AssertionError("payload permutation failed")
    return start, logs


def first(table, bits):
    state = 0
    for d, bit in enumerate(bits):
        state, ring = divmod(table[2*state+int(bit)], 2)
        if ring:
            return d
    return None


def check(n, m):
    if not 0 < m < n:
        raise ValueError("need 0 < states < length")
    start, logs = payloads(n)
    quiet = active = 0
    for table in product(range(2*m), repeat=2*m):
        for w, q in logs.items():
            d = first(table, q[:start+m])
            if d is not None:
                group = [x for x in logs if x[-m:] == w[-m:]]
                if len(group) != 1 << (n-m) or not any("1" in x for x in group):
                    raise AssertionError("missing nonterminating extension")
                if any(first(table, logs[x]) != d for x in group):
                    raise AssertionError("trigger times differ")
                active += 1
                break
        else:
            quiet += 1
    return quiet, active


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--length", type=int, default=5)
    ap.add_argument("--states", type=int, default=2)
    args = ap.parse_args()
    q, a = check(args.length, args.states)
    print(q+a, "bells with initial state zero")
    print(q, "silent on all inputs through the first", args.states, "payload samples")
    print(a, "already fired on at least one immortal input")


if __name__ == "__main__":
    main()
