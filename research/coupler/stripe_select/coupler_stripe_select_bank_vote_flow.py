"""Follow the physical nearest-neighbor cursor after a self-timed depth write."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG, check
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary


START = 8192
LAUNCH = START+7
SLOT = -7


@dataclass(frozen=True)
class Gate:
    tick: int
    site: int
    target: int
    source: int
    wait: int
    new: int
    guard: int


def initial(bits):
    """Supply initial cells at -7, -8, ... in that order."""
    row = seed(1, 1, 1)
    if not bits:
        return row
    return Row(binary(bits)[::-1]+"0"*(-SLOT-1)+row.data, SLOT-len(bits)+1)


def timing(bits, count):
    """Packed compiler. One trailing gate reveals the final choice."""
    row = initial(bits)
    lo = SLOT-count-1
    x = int(cone(row, lo, 32)[::-1], 2)
    for _ in range(LAUNCH):
        x ^= (x >> 1) | (x >> 2)
    ticks = 0
    choices = []
    for j in range(count+1):
        guard = SLOT-j+1-lo
        delay = 0
        while x >> guard & 1:
            x ^= (x >> 1) | (x >> 2)
            delay += 1
        if j:
            choices.append("W" if delay else "I")
        x ^= (x >> 1) | (x >> 2)
        ticks += delay+1
    return "".join(choices), ticks


def encode(word):
    if set(word)-set("IW"):
        raise ValueError("expected I for immediate or W for wait")
    bits = ""
    for i, want in enumerate(word):
        trial, _ = timing(bits+"0", i+1)
        if trial[:-1] != word[:i]:
            raise AssertionError("earlier decisions changed")
        bits += "0" if trial[-1] == want else "1"
    return bits


def follow(frames, lo, count):
    """Use only physical observations. A high guard moves the cursor east."""
    site = LAUNCH+SLOT
    gates = []
    delay = 0
    for v, frame in enumerate(frames[:-1]):
        t = LAUNCH+v
        index = site-(t+lo)
        a, b, c, d = map(int, frame[index-1:index+3])
        if not delay:
            target, source = a, b
            if gates and (source != gates[-1].new or c != gates[-1].guard):
                raise AssertionError(("missing handoff", t))
        if (a, b) != (target ^ (delay % 2), source ^ (delay % 2)):
            raise AssertionError(("lost pair", t))
        if c:
            site += 1
            delay += 1
            continue
        out, guard = map(int, frames[v+1][index-1:index+1])
        if out != target ^ source or guard != b ^ d:
            raise AssertionError(("wrong gate", t))
        gates.append(Gate(t+1, site, target, source, delay, out, guard))
        delay = 0
        if len(gates) == count:
            break
    if len(gates) != count:
        raise AssertionError("incomplete chain")
    return gates


def replay(bits="", count=32, backend="auto"):
    if count < 1:
        raise ValueError("supply at least one choice")
    row = initial(bits)
    expected, ticks = timing(bits, count)
    lo = SLOT-count-1
    windows = [(START-2048+15, START-2048+16, 1), (START, START-32, 34),
               (START, START+3, 29)]
    windows.extend((START+v, START-v-1, 9) for v in range(8))
    windows.extend((t, t+lo, count+4) for t in range(LAUNCH, LAUNCH+ticks+1))
    engine, frames = sample(row, windows, backend)
    if frames[2] != TAG:
        raise AssertionError("missing word")
    launch = check(START, frames[0], frames[1], frames[3:11])
    if launch.depth != -SLOT or START+launch.delay+3+launch.side != LAUNCH:
        raise AssertionError("wrong launch")
    gates = follow(frames[11:], lo, count+1)
    if gates[0].source != launch.new:
        raise AssertionError("missing corrected payload")
    choices = "".join("W" if g.wait else "I" for g in gates[1:])
    if choices != expected or gates[-1].tick != LAUNCH+ticks:
        raise AssertionError("physical and packed traces differ")
    return engine, choices, gates


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="IWWIWIIWIIWWWWII")
    parser.add_argument("--count", type=int, default=128)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    bits = encode(args.word)
    engine, choices, gates = replay(bits, max(len(bits), args.count), args.backend)
    if not choices.startswith(args.word):
        raise AssertionError("wrong program")
    print(engine, "initial", bits, "choices", choices)
    print("gates", len(gates), "east moves", sum(g.wait for g in gates))
    print(gates[0])
    print(gates[-1])


if __name__ == "__main__":
    main()
