"""Bobbin label sweep, raw source dates and scheduled echo checks."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.coupler.corridor_live.coupler_corridor_live import P
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import X, load, raw
from research.general.rule30.rule30 import binary


def tile(c):
    start = 1 if c == "0" else 6
    return "0"*start+"1"*10+"0"*(10-start)


def prepared(bits, r):
    bits = binary(bits)
    if len(bits) < 2 or r < 0:
        raise ValueError("two comparison bits, optional label and nonnegative delay required")
    a, b, label = bits[0], bits[1], bits[2:]
    w = load("".join(map(tile, label))+a+b+a*3+"1")
    n = len(label)
    j = 780*n+201
    k = 2**(30*n+100)+29+23*int(a)+5*int(b)+66*r
    d, rem = divmod(P*(2**(j+1)*k-launch(0, w)), 33)
    if rem != 2:
        raise AssertionError("alignment")
    return w, d


@dataclass(frozen=True)
class Trace:
    bits: str
    earlier_writes: int
    command: int
    head: int
    first_empty: int | None
    launch: int
    sample: int
    echoes: int
    reception: int
    first_miss: int | None


def check(bits, r=0):
    w, d = prepared(bits, r)
    a, b, label = bits[0], bits[1], bits[2:]
    n = len(label)
    i = 260*n+67
    tape = raw(w, 270*n+101)
    for t, c in enumerate(label):
        for u in range(10):
            step = 200*n+61+60*t+(7 if c == "1" else 2)+5*u
            if tape[step][0] != "1" or tape[step+1] != tape[step][1:]+"0":
                raise AssertionError("earlier write")
    head = int(tape[i][0])
    if head != int(a == b) or tape[i+1] != tape[i][1:]+X*head:
        raise AssertionError("generated comparison")
    empty = tape.index("") if "" in tape else None
    if empty is None:
        if not head or tape[-1] != tape[-6]:
            raise AssertionError("missing cycle")
    elif head or empty != 270*n+82+15*int(a):
        raise AssertionError("exhaustion")
    j = 3*i
    start = P*(launch(j, tape[i])-launch(0, w))
    sample = start+3*P*(1 << j)
    reception = 33*d+2
    echoes, rem = divmod(reception-sample, P << (j+2))
    if rem or echoes < 2**(30*n+97)+33*r:
        raise AssertionError("echoes")
    if empty is not None and reception <= 2048*P*(launch(3*empty, "")-launch(0, w)):
        raise AssertionError("pre-exhaustion contact")
    return Trace(bits, 10*n, i, head, empty, start, sample, echoes,
                 reception, None if head else 605*d+171)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--delay", type=int, default=0)
    args = parser.parse_args()
    t = check(args.bits, args.delay)
    print(t.bits, "writes", t.earlier_writes, "command", t.command,
          "head", t.head, "first empty", t.first_empty,
          "reception bit length", t.reception.bit_length())
