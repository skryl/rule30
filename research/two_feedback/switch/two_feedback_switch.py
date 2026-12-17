"""Raw PC and Y-zero signals exchange roles on an autonomous Rule 30 board."""
import argparse
from itertools import product
from typing import NamedTuple

from research.general.recurrent_program.recurrent_program import _ground
from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.control.two_feedback_control import LEVELS, MAPS, Rule, seed, synthesize
from research.two_feedback.parity.two_feedback_parity import DETECTOR
from research.two_feedback.full.two_feedback_search import path


TOP = (0, 1, 1, 0, 0, 0)
END = (0, 0, 1, 0, 0, 1)
SAMPLES = {"pc": (11, 69), "y": (37, 57)}


def bits(y, pc):
    return (int(y > 0) ^ pc)+2*pc


def decode(level):
    pc, lo = divmod(level, 2)
    return lo ^ pc, pc


def certificates():
    """Regenerate all eight single-edit paths for the exchange slot."""
    for l, w in enumerate(LEVELS):
        for tap in ("y", "pc"):
            t, j = SAMPLES[tap]
            z = w << 57 | int(_ground(57), 2)
            a, b, first = path(z, 159, t)
            k = 57+j-t
            y, pc = decode(l)
            assert (a[-1] >> k) & 1 == 1-(y if tap == "y" else pc)
            v, e, middle = path(a[-1] ^ (1 << k), b[-1], 39-t)
            u, s, last = path(v[-1] << 741 | int(_ground(741), 2), e[-1]+741, 507)
            assert s[-1] >= 102 and u[-1] & MASK == LEVELS[(l+3) % 4]
            yield l, tap, first, middle, last


def _finals():
    result = {}
    for v in product(range(3), repeat=6):
        b, c = v[:2]
        if c == int(b != 0):
            continue
        w = (0,)+v
        f = range(4)
        for i in w:
            f = tuple(MAPS[i][l] for l in f)
        if all(l % 2 == 0 for l in f):
            mask = sum((l == 0) << j for j, l in enumerate(f))
            result.setdefault(mask, w)
    return result


FINALS = _finals()


def compile_board(rules, x, y, pc, q=0):
    """Compile the tape independently of the PC bit and low input."""
    if min(x, y) < 0 or pc not in (0, 1):
        raise ValueError("expected nonnegative counters and a PC bit")
    h = max(y-1, 0)
    w, times = [], []
    for i in range(x+1):
        if not 0 <= q < len(rules):
            raise ValueError("invalid schedule label")
        rule = rules[q]
        times.append(546*len(w))
        if i == x:
            if rule.accept not in range(16):
                raise ValueError("acceptance mask must have four bits")
            w.extend(END*max(0, h-x))
            w.extend(FINALS[rule.accept])
        else:
            if i < h:
                w.extend(TOP)
            else:
                w.extend((0, 0, 0, 0)+synthesize(rule.transfer))
            q = rule.next
    return seed(w, bits(y, pc)), tuple(times)


class Sample(NamedTuple):
    tick: int
    center: int
    x_zero: int
    pc: int
    y_zero: int
    exchanged_pc: int
    exchanged_zero: int


class Trace(NamedTuple):
    samples: tuple[Sample, ...]
    hits: tuple[int, ...]


def replay(row, times, edit=None):
    """Run one cone. The optional edit is a pair (lap, 'pc' or 'y')."""
    k, rem = divmod(len(row.data)-102, 72)
    if rem or row.start != -66*k or row.left != "10" or row.right != "0":
        raise ValueError("invalid board geometry")
    if (not times or times[0] != 0 or any(b <= a for a, b in zip(times, times[1:]))
            or any(t % 546 for t in times) or times[-1]+7*546 > 13*k):
        raise ValueError("invalid boundary samples")
    if edit is not None and (not 0 <= edit[0] < len(times) or edit[1] not in SAMPLES):
        raise ValueError("edit needs a valid lap and tap")
    horizon = 13*k+27
    lo, hi = -64-horizon, 101+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    samples, hits = [], []
    turns = {t: i for i, t in enumerate(times)}
    for t in range(horizon+1):
        if t in turns:
            n = turns[t]
            center = 6*k-252*(t//546)
            j = center-lo-t
            x_zero, pc, zero = ((z >> (j+i)) & 1 for i in (-1598, 77, 80))
            assert (z >> j) & MASK == LEVELS[bits(1-zero, pc)]
        if t-11 in turns:
            j = center+69-lo-t
            assert (z >> j) & 1 == 1-pc
            if edit == (n, "pc"):
                z ^= 1 << j
        if t-37 in turns:
            j = center+57-lo-t
            if edit != (n, "pc"):
                assert (z >> j) & 1 == zero
            if edit == (n, "y"):
                z ^= 1 << j
        if t-546 in turns:
            j = center-252-lo-t
            samples.append(Sample(t-546, center, x_zero, pc, zero,
                                  (z >> (j+77)) & 1, (z >> (j+80)) & 1))
        if (z >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    return Trace(tuple(samples), tuple(hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("pc", type=int, choices=(0, 1))
    parser.add_argument("transfer", nargs="+", help="outputs indexed by XOR-coded packet, e.g. 1230")
    parser.add_argument("--accept", type=lambda s: int(s, 0), default=12)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--tap", choices=SAMPLES, default="y")
    args = parser.parse_args()
    rules = tuple(Rule((i+1) % len(args.transfer), tuple(map(int, f)), args.accept)
                  for i, f in enumerate(args.transfer))
    row, times = compile_board(rules, args.x, args.y, args.pc)
    trace = replay(row, times, None if args.edit is None else (args.edit, args.tap))
    for s in trace.samples:
        print(s)
    print("hits", trace.hits)
