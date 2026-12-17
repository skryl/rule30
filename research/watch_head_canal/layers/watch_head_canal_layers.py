"""Select a late generated Queue bit without a supplied layer count."""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import binary
from research.watch_head_canal.parity.watch_head_canal_parity import PARITY, Slot, select, tape


def expand(word):
    return "".join("0001" if a == "1" else "0100" for a in binary(word))


def stack(depth, word):
    if depth < 0:
        raise ValueError("negative layer count")
    w = tape(word)
    for _ in range(depth):
        w = expand(w)
    return w


def stride(n):
    if n < 0:
        raise ValueError("negative length")
    step = 1
    while n and not n % 16:
        n //= 4
        step *= 4
    return step


def inspect(word, extra=0):
    """Only the literal starting tape and the extra distance are inputs."""
    step = stride(len(binary(word)))
    coarse = word[step-1::step]
    base = select(PARITY, coarse, extra)
    prior = 4*((len(word)-len(coarse))//3)
    time = ((launch(0, coarse)+base.strobe) << (3*prior))-launch(0, word)
    return Slot(base.z, prior+base.count, time, extra)


def check(depth, word, extra=0):
    v = stack(depth, word)
    s = inspect(v, extra)
    generations = tuple(4**i * len(tape(word)) for i in reversed(range(depth+1)))
    boundaries = {}
    start = 0
    for i, length in enumerate(generations):
        boundaries[start] = depth-i
        start += length
    boundary = start
    h = word.count("1")
    prior = (len(v)-len(tape(word)))//3
    if (stride(len(v)) != 4**depth or s.count !=
            4*prior+12*len(word)+2*h+6):
        raise AssertionError("length calculation")
    writes = 0
    for i, (phase, data) in enumerate(PARITY.states(v, s.count)):
        if i in boundaries and (phase or data != stack(boundaries[i], word)):
            raise AssertionError("generation restored incorrectly")
        if i == boundary and data != "0"*(4*len(word)+2*h+1)+"1":
            raise AssertionError("penultimate generation")
        if i < s.count and not phase and data.startswith("1"):
            raise AssertionError("earlier mark")
        if i < s.count-1 and data[0] == "1" and PARITY.rules[phase]:
            writes += 1
        if i == s.count-1 and (phase, data) != (1+2*(h % 2), "1"):
            raise AssertionError("last command")
    if (i != s.count or (phase, data) != (0 if h % 2 else 2, str(h % 2)) or
            s.strobe+launch(0, v) != launch(3*i, data) or
            writes != prior+3*len(word)+h+2):
        raise AssertionError("checks after selection")
    return s, writes, s.arrival if not phase else None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", nargs="?", type=int, default=2)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--extra", type=int, default=0)
    args = parser.parse_args()
    s, writes, first = check(args.depth, args.word, args.extra)
    print("initial size", len(stack(args.depth, args.word)), "generations", args.depth+2)
    print("commands", s.count, "earlier appends", writes)
    print("last write tick uses", s.time.bit_length(), "bits")
    print("alarm", "never" if first is None else f"first tick uses {first.bit_length()} bits")
