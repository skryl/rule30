"""Three live bits, a conditional pulse counter and a common period-500 supply.

The loader writes one site per operand. Observation decodes measured
pulse lengths and three-bit histories without using the input values.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return.bobbin_logic_return_tail_prime import FIELDS, Q
from research.general.grid_revisit.grid_revisit_majority_signed import HEADER
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

MARKERS = {
    "000": "200122012201221212002122021220",
    "001": "202121212121212121200012121220",
    "010": "20020200212200020212212121221200212",
    "011": "20021220021221212201222120021201212",
    "100": "200122012201221212002121221201212",
    "101": "20212121212121212120001220002020",
    "110": "200202002122001212201220122020",
    "111": "20021220021221200020201221212202",
}
RECORD = {"P": "104102", "C": "033143322402"}
WIDTH = {"P": 198, "C": 500}
TICKS = {"P": 132, "C": 336}


def tiles(word):
    return "".join(f"{w:0{m}b}"[::-1] for m, w in (FIELDS[int(c)] for c in word))


def wire(op, bit):
    return tiles(RECORD[op] + ("2" if bit == "0" else "10"))


def prepare(ops, data):
    """Direct placement of all raw fields before the common eight-tick advance."""
    words = "".join(wire(op, b) for op, b in zip("PPP"+ops, data, strict=True))
    prefix = HEADER + words
    stock = wire("C", "0")
    text = prefix + stock*2
    x = int(text[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    mid = len(prefix)+16
    y = f"{x % (1 << (mid+500)):0{mid+500}b}"
    return Row(y[-mid:], -15, left=y[:500][::-1])


@dataclass(frozen=True)
class Layout:
    ops: str
    pins: tuple[int, ...]
    template: Row

    def load(self, state, inputs):
        if len(binary(state)) != 3 or len(binary(inputs)) != len(self.ops):
            raise ValueError("need three initial bits and one bit per command")
        row = self.template
        data = bytearray(row.data, "ascii")
        for site, bit in zip(self.pins, (state+inputs).encode(), strict=True):
            data[site-row.start] = bit
        return Row(data.decode(), row.start, row.left)

    def frames(self, visits):
        """Yield the boundary time, relative offset, instruction and delay bound."""
        if visits < 0:
            raise ValueError("negative visit count")
        t = 388
        base = sum(WIDTH[c] for c in self.ops)
        upper = 3
        for op in self.ops+"C"*visits:
            yield t, base, op, upper
            t += TICKS[op]
            base -= WIDTH[op]
            upper += int(op == "C")


@lru_cache(maxsize=16)
def layout(ops):
    if set(ops)-RECORD.keys():
        raise ValueError("use P to push and C to check")
    template = prepare(ops, "0"*(3+len(ops)))
    pins = []
    site = 17
    for op in ("PPP"+ops)[::-1]:
        pins.append(site)
        site += WIDTH[op]
    if any(template[p] for p in pins):
        raise RuntimeError("nonzero template pin")
    return Layout(ops, tuple(reversed(pins)), template)


@dataclass(frozen=True)
class Visit:
    state: str
    count: int
    test: int | None
    contact: tuple[int, int] | None


def observe(row, ops, visits, *, backend="auto", flip=None):
    """Decode a whole orbit. An optional diagnostic flip is (tick, physical site)."""
    order = list(layout(ops).frames(visits))
    if not order:
        raise ValueError("request at least one command or tail visit")
    windows = set()
    for t, d, op, upper in order:
        # Read all possible pulse/marker positions and every candidate comparison.
        for r in range(12*upper+35):
            windows.add((t+r, d+t+r+1, 2))
        if op == "C":
            for i in range(upper+1):
                u = t+12*i+30
                windows.add((u, d+u-15, 1))
    windows = sorted(windows)
    engine, raw = sample(row, windows, backend, flip=flip)
    values = dict(zip(windows, raw, strict=True))
    trace = []
    for t, d, op, upper in order:
        trits = "".join(str(min(int(values[t+r, d+t+r+1, 2], 2), 2))
                        for r in range(12*upper+35))
        i = 0
        while trits.startswith(Q, 12*i):
            i += 1
        states = [s for s, text in MARKERS.items() if trits.startswith(text, 12*i)]
        if i > upper or len(states) != 1:
            raise RuntimeError(f"could not identify a unique register at tick {t}")
        point = bit = None
        if op == "C":
            u = t+12*i+30
            point = (u, d+u-15)
            bit = int(values[u, d+u-15, 1])
        trace.append(Visit(states[0], i, bit, point))
    return engine, trace


def model(state, ops, inputs, visits):
    """Independent prediction for a completed, unedited replay."""
    count = 3
    for op, z in zip(ops+"C"*visits, inputs+"0"*visits, strict=True):
        if op == "P":
            yield state, count, None
            state = state[1:]+z
        else:
            g = int(state == "010")
            yield state, count, g
            y = state[2]
            count += g
            state = str(int(y == "0" and not g))+str(int(y == "0"))+z


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("state")
    parser.add_argument("ops", nargs="?", default="")
    parser.add_argument("inputs", nargs="?", default="")
    parser.add_argument("--visits", type=int, default=5)
    parser.add_argument("--flip", type=int, help="zero-based comparison index in the periodic tail")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    design = layout(args.ops)
    row = design.load(args.state, args.inputs)
    engine, trace = observe(row, args.ops, args.visits, backend=args.backend)
    if [(v.state, v.count, v.test) for v in trace] != list(
            model(args.state, args.ops, args.inputs, args.visits)):
        raise RuntimeError("physical orbit disagrees with the reference")
    print(engine, "pins", *design.pins)
    if args.flip is not None:
        if not 0 <= args.flip < args.visits-1:
            parser.error("the flip must precede at least one subsequent visit")
        j = len(args.ops)+args.flip
        if trace[j].state[1:] != "10":
            parser.error("the chosen contact must have a 010 or 110 register")
        print("diagnostic flip at", trace[j].contact)
        _, trace = observe(row, args.ops, args.visits, backend=args.backend, flip=trace[j].contact)
    print("stage  bits   pulses   test  (tick, site)")
    for j, v in enumerate(trace):
        print(f"{j:5}  {v.state} {v.count:8}   {str(v.test):4}  {v.contact}")


if __name__ == "__main__":
    main()
