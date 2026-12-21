"""A stationary weighted-sum receiver with sixteen simultaneous logic outputs.

One raw cell per input on a finite zero-background board. All sample times
and positions are fixed before loading the input.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_rotor as rotor
from research.general.lookup.selector import SLOT, START, _fast, _slow
from research.general.grid_revisit.grid_revisit_visit import Q, feed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

POST = -10967
LOW = -8972
HIGH = -8948
STEP = 168
PINS = (2, 6, 24, 21, 20, 18, 9, 22, 4, 3, 5, 0, 7, 10, 1, 19)


@dataclass(frozen=True)
class Receiver:
    weights: tuple[int, ...]
    tick: int
    start: int
    template: bytes
    inputs: tuple[int, ...]

    def row(self, value):
        """Set only the distinct positive literals in the compiled template."""
        if not isinstance(value, int) or not 0 <= value < 1 << len(self.inputs):
            raise ValueError("input does not fit")
        data = bytearray(self.template)
        for i, site in enumerate(self.inputs):
            data[site-self.start] = 48 + ((value >> i) & 1)
        return Row(data.decode(), self.start)

    def sample(self, value, backend="auto"):
        """Return all scheduled observations, including unrestricted later values."""
        row = self.row(value)
        windows = [(self.tick + STEP*m, p, w) for m in range(sum(self.weights)+1)
                   for p, w in ((POST, 1), (LOW, HIGH-LOW+1))]
        engine, words = sample(row, windows, backend)
        return engine, list(zip(words[::2], words[1::2]))

    def read(self, value, backend="auto"):
        """Observe the first scheduled low and the corresponding 16 raw truth bits."""
        engine, samples = self.sample(value, backend)
        for m, (flag, bits) in enumerate(samples):
            if flag == "0":
                return engine, m, tuple(int(bits[HIGH-LOW-j]) for j in PINS)
        raise AssertionError("no low by the programmed deadline")


@lru_cache(maxsize=8)
def compile_row(weights):
    """Compile the board without knowing the data or the sum it will select."""
    if any(not isinstance(w, int) or w < 0 for w in weights):
        raise ValueError("expected nonnegative integer weights")
    k = len(weights)
    bound = sum(weights)
    delay = 364+360*k+480*bound
    wall = 578+534*k+760*bound
    shift = wall-delay
    width = 30122+534*k+928*bound

    parts = [START]
    inputs = []
    cursor = len(START)
    for w in weights:
        inputs.append(shift-cursor-195)
        part = _fast(1)+_fast(1)+_fast(0)+SLOT[1]*(5*w)
        cursor += len(part)
        parts.append(part)
    parts.append(_slow(0))
    prefix = "".join(parts)
    if len(prefix)+178 != wall:
        raise AssertionError("initializer width mismatch")

    front = rotor.scan.MEDIUM.front+"1"
    fields = (rotor.scan.prime.FIELDS[int(c)] for c in front)
    entrance = "".join(f"{raw:0{w}b}"[::-1] for w, raw in fields)
    remaining = width-wall-len(entrance)
    entrance += (rotor.PERIOD*((remaining+13)//14))[:remaining]
    # Both unscans in Receiver.installed are identities here. The checks
    # cover the exact finite truncation used by this instance.
    supply = _fast(1)+entrance
    for bits in (entrance, supply):
        v = int(bits[::-1], 2)
        if (feed(v, Q) ^ v) & ((1 << len(bits))-1):
            raise AssertionError("supply is not Q-stable")

    x = int((prefix+supply)[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    data = f"{x & ((1 << width)-1):0{width}b}".encode()
    start = shift+1-width
    if any(data[p-start] != 48 for p in inputs):
        raise AssertionError("expected zero input template")
    return Receiver(weights, delay+18576, start, data, tuple(inputs))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--weights", default="1,2,4,8")
    parser.add_argument("--value", type=lambda s: int(s, 0), default=13)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    weights = tuple(int(w) for w in args.weights.split(","))
    receiver = compile_row(weights)
    engine, m, result = receiver.read(args.value, args.backend)
    expected = sum(w*((args.value >> i) & 1) for i, w in enumerate(weights))
    if m != expected or result != tuple((f >> (m%4)) & 1 for f in range(16)):
        raise AssertionError((m, result))
    print(engine, len(receiver.template), "cells, input sites", *receiver.inputs)
    print("First scheduled low at site", POST, "tick", receiver.tick+STEP*m)
    print("Weighted sum", m, "truth bits", "".join(map(str, result)))


if __name__ == "__main__":
    main()
