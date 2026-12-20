"""A single physical copy of each input bit launches a weighted pulse count.

The optional ROM is a precompiled decision on that count. Every one of
the 256 functions takes the same 2816 ticks and reports at site -1397.
The simulator receives only the finite row and fixed sampling coordinates.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_lookup import (
    TICKS, WIDTH, load, wide,
)
from research.general.grid_revisit.grid_revisit_visit import Q, feed
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.grid_revisit.grid_revisit_visit_quad_meet import FENCE
from research.general.lookup.selector import SLOT, START, _fast, _slow, field
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


RECODE = field("110110100110110100000")


@dataclass(frozen=True)
class Launch:
    weights: tuple[int, ...]
    pins: tuple[int, ...]       # signed positions, least significant bit first
    template: bytes           # initial row in increasing physical order
    payload: str              # passive receiver, in increasing ray order
    ticks: int
    cut: int

    def row(self, value):
        """Set each variable once, leaving every other initial cell unchanged."""
        if not isinstance(value, int) or not 0 <= value < 1 << len(self.pins):
            raise ValueError("input does not fit")
        data = bytearray(self.template)
        for j, pin in enumerate(self.pins):
            data[len(data)-1+pin] = 48 + ((value >> j) & 1)
        return Row(data.decode(), 1-len(data))

    def check(self, value, backend="auto"):
        """Verify the pulse word and payload at the physical port."""
        row = self.row(value)
        count = sum(w*((value >> j) & 1) for j, w in enumerate(self.weights))
        target = Q*count + FENCE
        first = self.ticks-self.cut+1
        windows = [(self.ticks+i, first+i, 2) for i in range(len(target))]
        if self.payload:
            windows.insert(0, (self.ticks, first-len(self.payload), len(self.payload)))
        used, data = sample(row, windows, backend)
        if self.payload and data.pop(0)[::-1] != self.payload:
            raise AssertionError("receiver mismatch at handoff")
        trace = "".join(str(min(int(pair, 2), 2)) for pair in data)
        if target != trace:
            raise AssertionError((value, target, trace))
        return used, count


@lru_cache(maxsize=8)
def launch(weights, payload=""):
    """Each weight costs 152 fixed cells per unit after a 534-cell input lane.

    Q-invariant programs need no preparation. Otherwise undo the known
    input-independent clock prefix, including the final 20 conversion pulses.
    """
    if any(not isinstance(w, int) or w < 0 for w in weights):
        raise ValueError("weights must be nonnegative integers")
    if set(payload) - {"0", "1"}:
        raise ValueError("expected a binary payload")
    v = int(payload[::-1] or "0", 2)
    image = payload
    if (feed(v, Q) ^ v) & ((1 << len(payload))-1):
        periods = 41 + 30*len(weights) + 8*sum(weights)
        image = unscan(Q*periods, payload)
    data = [START]
    pins = []
    cursor = len(START)
    for w in weights:
        pins.append(-cursor-195)
        lane = _fast(1) + _fast(1) + _fast(0) + SLOT[1]*w
        data.append(lane)
        cursor += len(lane)
    data += [_slow(0), RECODE]
    cut = cursor+len(data[-2])+len(RECODE)
    stock = "".join(data) + image
    # Eight ticks before exposing the raw input positions. No query is present.
    x = int(stock[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    n = len(stock)
    template = f"{x & ((1 << n)-1):0{n}b}".encode()
    if cut != 754+534*len(weights)+152*sum(weights) or any(template[n-1+p] != 48 for p in pins):
        raise AssertionError("bad launch geometry")
    return Launch(weights, tuple(pins), template, payload,
                  484+360*len(weights)+96*sum(weights), cut)


def binary(k, scale=1, payload=""):
    if k < 0 or scale < 0:
        raise ValueError("negative arity or scale")
    return launch(tuple(scale << j for j in range(k)), payload)


def read(mask, address, backend="auto"):
    """Replay the unmodified full orbit. Never use the count to choose a tap."""
    circuit = binary(3, payload=load(mask))
    tick = circuit.ticks + TICKS
    position = tick - (circuit.cut+WIDTH-1)
    used, bits = sample(circuit.row(address), [(tick, position, 1)], backend)
    return used, int(bits[0])


def read_wide(word, address, backend="auto"):
    """Run a checked four-input certificate, e.g. parity with word 57783200."""
    circuit = binary(4, payload=wide(word))
    used, bits = sample(circuit.row(address), [(4842, -2411, 1)], backend)
    return used, int(bits[0])


def verify(backend="auto"):
    for mask in range(256):
        for address in range(8):
            used, bit = read(mask, address, backend)
            if bit != (mask >> address) & 1:
                raise AssertionError((mask, address, bit))
    return used


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mask", type=lambda x: int(x, 0), default=0x96)
    parser.add_argument("--address", type=int, default=5)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    if args.exhaustive:
        print(verify(args.backend), "verified 2048 finite Rule 30 orbits")
        return
    circuit = binary(3, payload=load(args.mask))
    used, count = circuit.check(args.address, args.backend)
    print(used, "pins", *circuit.pins, "ticks", circuit.ticks, "pulses", count)
    _, bit = read(args.mask, args.address, args.backend)
    print("tick 2816, site -1397, raw output", bit)


if __name__ == "__main__":
    main()
