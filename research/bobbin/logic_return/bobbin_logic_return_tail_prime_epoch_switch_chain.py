"""Compile dyadic hold/flip schedules and isolate a one-cell control.

The direct moving-frame implementation advances every Rule 30 tick,
including the whole east period. The separate orbit_fast check evolves a
full light cone in stationary coordinates. Neither inserts commands.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from . import bobbin_logic_return_tail_prime_epoch_switch as switch


def _boundary():
    """Site t+1 and t+2 at time t supply the missing inputs of rays 0 and 1."""
    period = len(switch.WIND)
    mask = (1 << period)-1
    east = start = int(switch.WIND[::-1], 2)
    carries = []
    for _ in range(switch.COMMAND):
        carries.append(int(bool(east & 3)) | ((east & 1) << 1))
        extended = east | (east << period)
        east ^= ((extended >> 1) | (extended >> 2)) & mask
    if east != start:
        raise AssertionError("east period did not return")
    return tuple(carries)


def trace(payloads, commands, width=32):
    """Run independent lanes separated by two masked guard bits."""
    if not payloads or min(payloads) < 0 or commands < 1 or width < 10:
        raise ValueError("need nonnegative loads, positive duration and ten or more rays")
    if max(payloads).bit_length() > width:
        raise ValueError("payload exceeds sampled window")
    size = switch.BASE + width
    stride = size + 2
    mask = (1 << size)-1
    lanes = sum(1 << (i*stride) for i in range(len(payloads)))
    keep = mask*lanes
    header = int(switch.row(0, 0).data, 2)
    x = sum(int(switch.row(0, p).data, 2) << (i*stride)
            for i, p in enumerate(payloads))
    carry = tuple(c*lanes for c in _boundary())
    out = [[p] for p in payloads]
    for j in range(commands):
        for c in carry:
            x = (x ^ ((x << 1) | (x << 2) | c)) & keep
        for i, words in enumerate(out):
            y, low = divmod(x >> (i*stride) & mask, 1 << switch.BASE)
            if low != header:
                raise AssertionError(("missing return", i, j, low))
            words.append(y)
    return out


def stage(t):
    return 14+16*t


def gate(i, launch=0):
    return stage(launch+(1 << i)-1)


def decisions(words, taps, launch=0):
    """Low bit first. True means the raw target changed."""
    return sum((((words[gate(i, launch)] ^ words[gate(i+1, launch)]) >> tap) & 1) << i
               for i, tap in enumerate(taps[1:]))


@dataclass(frozen=True)
class Program:
    taps: tuple
    patches: tuple

    @property
    def depth(self):
        return len(self.taps)-1

    def install(self, schedule, suffix=0):
        if not 0 <= schedule < len(self.patches) or suffix < 0:
            raise ValueError("invalid schedule or suffix")
        return self.patches[schedule] | (suffix << self.taps[-1])

    def isolate(self, history):
        """Vary one bit at a time between the two possible next decisions."""
        k = self.depth-1
        if not 0 <= history < 1 << k:
            raise ValueError("wrong history size")
        a = self.patches[history]
        b = self.patches[history | (1 << k)]
        lo, hi = self.taps[-2:]
        if (a ^ b) & ((1 << lo)-1):
            raise AssertionError("earlier program changed")
        # First try the actual rank, all other sites in its block blank.
        # Prefer a pair with the same old target at the instant of the write.
        initial = a % (1 << lo)
        cases = [b ^ ((a ^ b) & ((1 << j)-1)) for j in range(lo, hi+1)]
        left, right, *runs = trace([initial, initial | (1 << lo), *cases], gate(self.depth))
        if (((left[gate(k)] ^ right[gate(k)]) >> hi) & 1 == 0 and
                decisions(left, self.taps) != decisions(right, self.taps)):
            return lo, initial
        bits = [decisions(r, self.taps) for r in runs]
        if bits[0] != history | (1 << k) or bits[-1] != history:
            raise AssertionError(("unexpected endpoints", bits))
        for j in range(hi-lo):
            if bits[j] != bits[j+1]:
                if cases[j] ^ cases[j+1] != 1 << (lo+j):
                    raise AssertionError("pair does not differ in one cell")
                return lo+j, cases[j] & ~(1 << (lo+j))
        raise AssertionError("missing control")


def compile_program(depth, direction=0):
    """Phase search is performed once, before the finite rows are loaded."""
    if depth < 1 or direction not in (0, 1):
        raise ValueError("positive depth and binary direction required")
    size = 1 << depth
    start = 19 | (direction << 8)
    words, = trace([start], gate(depth, size-1))
    taps = []
    for i in range(depth+1):
        diff = words[16 << i] ^ start
        tap = (diff & -diff).bit_length()-1
        if tap <= (taps[-1] if taps else 6):
            raise AssertionError(("need more sampled sites", i, tap))
        taps.append(tap)
    patches = [None]*size
    for q in range(size):
        key = decisions(words, taps, q)
        if patches[key] is not None:
            raise AssertionError(("duplicate schedule", key))
        patches[key] = words[16*q] % (1 << taps[-1])
    return Program(tuple(taps), tuple(patches))


def replay(program, suffixes=(0, 5)):
    """Check every compiled prefix with several independent high payloads."""
    cases = [program.install(q, v) for q in range(len(program.patches)) for v in suffixes]
    runs = trace(cases, gate(program.depth), max(32, max(cases).bit_length()))
    for n, words in enumerate(runs):
        expected = n // len(suffixes)
        actual = decisions(words, program.taps)
        if actual != expected:
            raise AssertionError(("compiled schedule", expected, actual))
    return len(runs)


def physical(program, history, backend="auto"):
    """One literal, both values, identical nonempty upper payload."""
    j, base = program.isolate(history)
    n = program.taps[-1]
    loads = [base | (v << j) | (5 << n) for v in range(2)]
    controls, operands, results = [], [], []
    for load in loads:
        engine, states, _ = switch.observations(0, load, gate(program.depth), backend, width=32)
        a = states[gate(program.depth-1)]
        b = states[gate(program.depth)]
        if decisions(states, program.taps[:-1]) != history:
            raise AssertionError("earlier decisions changed")
        controls.append(a >> j & 1)
        operands.append(a >> n & 1)
        results.append(b >> n & 1)
    if controls[0] == controls[1] or operands[0] ^ results[0] == operands[1] ^ results[1]:
        raise AssertionError(("missing branch", j, controls, operands, results))
    return engine, j, n, loads, controls, operands, results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    parser.add_argument("--direction", type=int, choices=(0, 1), default=0)
    parser.add_argument("--physical", type=int, metavar="HISTORY")
    args = parser.parse_args()
    result = compile_program(args.depth, args.direction)
    print("taps", result.taps, "prefixes", result.patches, flush=True)
    print("replayed", replay(result), flush=True)
    if args.physical is not None:
        print(*physical(result, args.physical))
