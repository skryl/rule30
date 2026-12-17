"""Independent checks for CopperDartResult.

The source calendar works for the full family. Physical checks use
small dyadic ranks or prescribed gaps and a shortened installation.
"""
from argparse import ArgumentParser
from itertools import product
import subprocess

from research.copper.flag.copper_flag import ANCHOR
from research.copper.fuse.copper_fuse import source
from research.copper.pad.copper_pad import predecessor
from research.copper.twice.copper_twice import age
from research.coupler.adjacent.coupler_adjacent import BASE
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET


def clock(n, sync):
    """Check all four source arms and both send and receive inequalities."""
    e = []
    for b in (0, 1):
        x, _, k, y, _, _ = source(n, 0, b)
        e.append(age(k, y)-age(0, x))
    stop = k+18+7*n
    h = 128 << (k+1)
    strides = tuple(640*e[1-b] if sync else 640 for b in (0, 1))
    times = tuple(p*u for p, u in zip(strides, e))
    links = sum(times) + 2*h + sum(strides)*age(stop+184, "") + 1
    for a, b in product((0, 1), repeat=2):
        x, _, _, y, end, _ = source(n, a, b)
        delta = age(k, y)-age(0, x)
        if strides[b]*delta != times[b] or strides[b] % 256 != 128:
            raise AssertionError("inconsistent activation")
        if not 2*h+87 < strides[b] << k:
            raise AssertionError("emission may overlap next command")
        if end and not strides[b]*(age(end, "")-age(0, x)) < links:
            raise AssertionError("receiver too close")
    return strides, times, links


def walk(x, ticks):
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def advance(rows, ticks, native):
    if not native:
        return [walk(x, ticks) for x in rows]
    if len(rows) > 4 or any(x.bit_length() > 128 for x in rows):
        raise ValueError("native runner accepts up to four 128-bit strips")
    words = [x >> s & ((1 << 64)-1) for x in rows for s in (0, 64)]
    words += [0]*(8-len(words))
    line = " ".join(map(str, [ticks, 1]+words)) + "\n"
    out = subprocess.check_output([native], input=line, text=True).splitlines()
    if list(map(int, out[0].split())) != words:
        raise AssertionError("changed initial words")
    w = list(map(int, out[1].split()))
    return [w[2*j] | w[2*j+1] << 64 for j in range(len(rows))]


def ranks(k, native=None):
    """Rank k+1 on the Flag anchor and its successors on both cleared lanes."""
    if k < 0:
        raise ValueError("expected nonnegative rank index")
    h = 128 << (k+1)
    anchor = sum(ANCHOR[i-98] << i for i in range(128))
    tip, = advance([anchor], h, native)
    first = (anchor ^ tip).bit_length()-1
    if first < 1:
        raise ValueError("insufficient width for rank")
    tail = f"{anchor:0128b}"[::-1][first+1:]
    zero = (anchor >> (first+1)) << (first+1)
    rows = [zero, zero | (1 << first)]
    second = advance(rows, 2*h, native)
    gaps = []
    for x, y in zip(rows, second):
        if x == y:
            raise ValueError("insufficient width for successor")
        gaps.append(first+1-(x ^ y).bit_length())
        if not 1 <= gaps[-1] <= 4*h:
            raise AssertionError("wrong successor")
    return first-98, tuple(gaps), tail

def install(gap, a, b, tail, setup):
    """Direct inverse, with the minimal safe number of downstream links."""
    if gap < 1 or setup < 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected positive gap, two bits and nonnegative setup")
    h = max(0, (gap-2)//2)
    d = 41*(setup+h+1)
    r = d + (34 if gap == 1 else 31) + h
    l = r-gap
    stock = BASE if gap == 1 else 0x04fc14be
    right = str(1-b)+"0"*(gap-1)+str(a)+tail
    strip = walk(int(right[::-1], 2), h)
    target = Row(f"{stock:034b}"[::-1], d+1, wall(2))
    start = d-41*(setup+h)+1
    row = [target[j+h] for j in range(start+setup, l)]
    row += [(strip >> j) & 1 for j in range(len(right))]
    for _ in range(setup+h):
        row = predecessor(row)
    return Row("".join(map(str, row)), start, wall(2)), l, r, d, h


def ranked(k, setup=2, native=None):
    """Validate both ranks directly on all four inverse-fitted initial rows."""
    tap, pair, tail = ranks(k, native)
    words = []
    expect = []
    for a, b in product((0, 1), repeat=2):
        row, l, r, _, _ = install(pair[a], a, b, tail, setup)
        start = r+len(tail)-setup-127
        words.append(sum(row[start+j] << j for j in range(128)))
        expect.append((r-setup-start, l-setup-start))
    h = 128 << (k+1)
    one = advance(words, h, native)
    two = advance(one, h, native)
    for i, word in enumerate(words):
        found = tuple((word ^ v[i]).bit_length()-1 for v in (one, two))
        if found != expect[i]:
            raise AssertionError(("wrong rank on installed row", i, found, expect[i]))
    return tap, pair, tail


def replay(gap, a, b, tail="", setup=0, backend="auto", *, retarget=None):
    row, l, r, d, h = install(gap, a, b, tail, setup)
    u, v = retarget if retarget is not None else (a, b)
    if u not in (0, 1) or v not in (0, 1):
        raise ValueError("expected two reassigned bits")
    edits = []
    if u != a:
        edits.append((setup, r))
    if v != b:
        edits.append((setup+h, l+h))
    launch = setup+h
    lock = 57 if gap == 1 else 44
    latency = 87 if gap == 1 else 74
    due = launch+latency+129*(d//41)
    receiver = [(t, 0, 17) for t in range(due+15)]
    probes = [(setup+t, l+t, gap+1-2*t) for t in range(h+1)]
    probes += [(launch+lock, d+1, 11), (launch+latency, d, 17)]
    windows = sorted(probes+receiver)
    mode, values = sample(row, windows, backend, flips=edits)
    rows = dict(zip(windows, values))
    for t, key in enumerate(probes[:-2]):
        actual = rows[key]
        wanted = str(1-b)+"0"*(gap-1-2*t)+str(u if t else a)
        if actual != wanted:
            raise AssertionError(("failed crossing", key, actual, wanted))
    seq = [rows[k] for k in receiver]
    first = next((i for i, w in enumerate(seq) if w.startswith("01")), None)
    broken = next((i for i in range(13, len(seq)) if seq[i][0] != seq[i-13][0]), None)
    if u and v:
        if first is not None or broken is not None:
            raise AssertionError("unexpected quiet alarm")
        if int(rows[probes[-2]][::-1], 2) not in LOCKS[(2+lock) % 13]:
            raise AssertionError("missing lock")
    else:
        if (first, broken) != (due, due+1):
            raise AssertionError(("wrong detector times", first, broken, due))
        for w in (seq[first], rows[probes[-1]]):
            if int(w[::-1], 2) != PACKET << 1:
                raise AssertionError("missing canonical packet")
    return mode, first, broken


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    parser.add_argument("--rank", type=int, default=6)
    args = parser.parse_args()
    tap, pair, suffix = ranked(args.rank, native=args.native)
    print("anchor", tap, "gaps", *pair)
    for a, b in product((0, 1), repeat=2):
        print(a, b, replay(pair[a], a, b, suffix, setup=2))
