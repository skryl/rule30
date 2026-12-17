"""Siren batch. Replay source trajectories, age arithmetic and clock calibration.

The full installed orbit is certified in Lean. The optional native trace
advances the real 40-cell header through 512 strobes, testing the general
calibration at a lower rank with synthetic offsets.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from subprocess import check_output

from research.compass_bell.overview.compass_bell import Target
from research.compass.siren.compass_siren import FLAG, encode, target, trace
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

TAG = Target(Program(("", "110", "")), 0)
HEADER = "".join(target(TAG).program.rules)
HALF = (len(HEADER)+1)//2
P = 1 << (HALF.bit_length()+HALF)


@dataclass(frozen=True)
class Pair:
    mark: int
    copies: int
    initial: int
    clock: int
    offset: int
    quiet_clock: int


@dataclass(frozen=True)
class Batch:
    rank: int
    common: int
    pairs: tuple


def check(s, n):
    """Use the compiled stream to recover timing, then test closed formulas."""
    if min(s, n) < 0:
        raise ValueError("expected nonnegative s,n")
    m = 27*s+13+3*n
    k = 4*m
    ell = 9*s+6+3*n
    pairs = []
    for j in range(s+1):
        r = 3*j+1
        stem = "0"*(3*j)+"010"*r+"0"*(18*(s-j)+2)
        quiet = stem+"1"+"0"*(m-len(stem)-1)
        a = list(trace(TAG, stem, k+12))
        b = list(trace(TAG, quiet, k+12))
        mark = 18*s+6-6*j
        if len(a) != k+13 or len(b) != k+13:
            raise AssertionError("early exhaustion")
        if any(e.burst for e in b) or next(e.pop for e in a if e.burst) != 4*mark+1:
            raise AssertionError("wrong onset")
        chunk = encode("110"*r)
        if (a[4*(mark-1)].tape != chunk or a[4*mark].appendant != FLAG
                or b[k].tape != chunk or b[k+12].tape != chunk):
            raise AssertionError("generated data lost")
        count = 0
        for i in range(4*(len(stem)+3*r), k, 4):
            x, y, z, u, v = a[i:i+5]
            if (x.tape != FLAG*(r+count) or y.appendant != z.appendant
                    or y.appendant != FLAG or u.tape != "0"+x.tape+FLAG
                    or v.tape != x.tape+FLAG):
                raise AssertionError("missing earlier copy")
            count += 1
        if count != ell-r or count < 5+3*n or a[k].tape != FLAG*ell:
            raise AssertionError("wrong train")
        e = age(0, encode(stem))
        q = age(0, encode(quiet))
        launch = age(k, a[k].tape)-e
        control = age(k, b[k].tape)-q
        if q-e != 2 << k or not 0 < control < launch:
            raise AssertionError("wrong quiet offset")
        if age(k+1, a[k+1].tape)-e-launch != 3 << k:
            raise AssertionError("wrong pop length")
        pairs.append((mark, count, e, launch, control))
    common = pairs[-1][3]
    rows = []
    for j, (mark, count, e, launch, control) in enumerate(pairs):
        delay = common-launch
        if delay != e-pairs[-1][2] or not 0 <= delay < (1 << k):
            raise AssertionError("missed pop")
        if j < s and delay & -delay != 1 << (12*j+5):
            raise AssertionError("wrong 2-adic order")
        rows.append(Pair(mark, count, e, launch, delay, control))
    return Batch(k, common, tuple(rows))


def tune(k, offsets, bit):
    """Reproduce the successive phase choices. bit is anti-periodic at 2^(k+1)."""
    h = 2 << k
    base = 0 if bit(1 << k) else h
    p = 1
    previous = h//2
    if not offsets or offsets[-1] != 0:
        raise ValueError("expected last offset 0")
    for delta in reversed(offsets[:-1]):
        step = delta & -delta
        if delta < 1 or not 0 < step < previous:
            raise ValueError("offset orders must be distinct and increasing")
        previous = step
        if not bit(base+(1 << k)+p*delta):
            p += h//step
    if p % 4 != 1:
        raise AssertionError("orientation changed")
    for delta in offsets:
        for word in (FLAG, "0000", FLAG*5, "1000", "1100"):
            t = base+p*(age(k, word)+delta)
            if bit(t) != int(word[0]) or bit(t+p*h) == int(word[0]):
                raise AssertionError("head polarity error")
    return base, p


def strip(phase):
    d = 128-len(HEADER)
    return int(HEADER[::-1], 2) << d | sum(
        ((COLUMNS[i] >> phase) & 1) << (d-i-1) for i in range(d))


def native_input():
    args = [P, 512]
    for phase in (4, 0, 1, 2):
        x = strip(phase)
        args.extend((x % (1 << 64), x >> 64))
    return " ".join(map(str, args))+"\n"


def calibrated(text):
    rows = [list(map(int, r.split())) for r in text.splitlines()]
    if len(rows) != 513 or any(len(r) != 8 for r in rows):
        raise ValueError("incomplete native run")
    seq = [r[0] | r[1] << 64 for r in rows]
    tap = (seq[0] ^ seq[256]).bit_length()-1
    if seq[0] != strip(4) or not 0 <= tap < 128-len(HEADER):
        raise AssertionError("missing lower tap")
    if any((a ^ b) >> tap != 1 for a, b in zip(seq, seq[256:])):
        raise AssertionError("not anti-periodic")

    def bit(t):
        return seq[t % 512] >> tap & 1

    offsets = tuple((13+2*j) << j for j in range(7))+(0,)
    return tap-(128-len(HEADER)), tune(7, offsets, bit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    args = parser.parse_args()
    for size in (0, 1, 3):
        batch = check(size, 0)
        print(size+1, "pairs, rank", batch.rank,
              "marks", [row.mark for row in batch.pairs],
              "prior copies", [row.copies for row in batch.pairs])
    if args.native:
        text = check_output([Path(args.native).resolve()], input=native_input(), text=True)
        print("rank-8 tap and calibration", calibrated(text))
