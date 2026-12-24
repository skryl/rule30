"""An autonomous two-register debit, parity write and recurring western boundary."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_reread as guard
from research.bobbin.relay import bobbin_relay_rail_twin_stage as stage
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide import inverse
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import RAW, STEM
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PLATE = 0x55F68C349EAE1
KEY = {
    "1000111010010010": (0, 0, 0, 35, 64),
    "1000111010001011": (0, 0, 1, 29, 47),
    "1000111010111101": (0, 1, 0, 27, 46),
    "1000111100001101": (0, 1, 1, 29, 51),
    "1000111100110011": (1, 0, 0, 15, 52),
    "1000111010001100": (1, 0, 1, 15, 47),
    "1000111100111101": (1, 1, 0, 34, 51),
    "1000111010111011": (1, 1, 1, 33, 47),
}


def scale(n, i, j):
    if not 0 <= i <= n or not 0 <= j <= n:
        raise ValueError("input outside square")
    k = 7*n + 50*(i+j) + 189*j
    m = 41*(2*n-i-j) + 155*(n-j)
    return k, m, 23*k + 10 + 30*m - j


def bias(n):
    return 45878*n + 634


@lru_cache(maxsize=4)
def _prefix(k, m, phase, rear, backend):
    raw, width = stage.program(k, m+3)
    n = stage.H + width
    arm = stage._prepare(stage.BEFORE, raw | STEM << width, width + 130)
    x = (stage.HEAD ^ (rear << 11)) | (arm << stage.H)
    for _ in range(13):
        x ^= (x << 1) | (x << 2)
    x &= (1 << (n+130)) - 1
    return inverse(x, n+130, 15*(phase+90)+28, backend), n


def launch(k, m, phase, rear, c, *, backend="auto"):
    """Program parameters do not depend on the parity, guard result or future visits."""
    if c not in (0, 1) or rear not in (0, 1) or min(k, m, phase) < 0:
        raise ValueError("invalid layout")
    x, n = _prefix(k, m, phase, rear, backend)
    x |= RAW << (n+130) | guard._records(c) << (n+407) | PLATE << (n+1315)
    return Row(f"{x:0{n+1366}b}", -958, "01")


def initial(n, i, j, c, *, backend="auto"):
    return launch(*scale(n, i, j), 1, c, backend=backend)


def trim(word):
    """Discard complete western 01 pairs. The east end is the last high."""
    if not word.endswith("1"):
        raise ValueError("missing right delimiter")
    i = 0
    while word.startswith("01", i):
        i += 2
    return word[i:]


def previous(word, count, *, backend="auto"):
    """Inverse analysis only. Each step needs at most three extra western sites."""
    x = "01" * ((3*count+4)//2) + word
    data = inverse(int(x, 2), len(x), count, backend)
    # The moving frame changes the western checkerboard phase at every tick.
    return trim(f"{data:0{len(x)}b}"[count % 2:])


def marked(word):
    return word[:10] in ("1000111100", "1000111010")


def root(word, *, backend="auto"):
    """Find the exact first inverse gate for a word from this family."""
    lo, hi = 0, 1
    while not marked(previous(word, hi, backend=backend)):
        lo, hi = hi, 2*hi
    while lo+1 < hi:
        mid = (lo+hi)//2
        if marked(previous(word, mid, backend=backend)):
            hi = mid
        else:
            lo = mid
    return hi, previous(word, hi, backend=backend)


def stage_pair(word, *, backend="auto"):
    """Read the two stage counts from a marked word without a time coordinate."""
    b, _, _, lag, ray = KEY[word[:16]]
    size = len(word) - 13095 - ray
    candidates = []
    for k in range(size//2932+1):
        m, rem = divmod(size-2932*k, 3493)
        if rem == 0 and m <= 34*k:
            candidates.append((k, m))
    if not candidates:
        raise ValueError("missing stage decomposition")
    while len(candidates) > 1:
        low, high = sorted([candidates.pop(), candidates.pop()],
                           key=lambda pair: 23*pair[0] + 30*pair[1])
        k, m = low
        v = min(k, high[0])
        tick = 15*(23*k+30*m+116+4*b+132*v) + lag
        pin = tick - (45+2932*v)
        _, [bit] = sample(Row(word, 1-len(word), "10"), [(tick, pin, 1)], backend)
        candidates.append(low if bit == "0" else high)
    return candidates[0]


def decode(word, n=None, *, backend="auto"):
    """On the unbounded family n=i+j, omit n. This external inverse can be expensive."""
    age, origin = root(word, backend=backend)
    k, m = stage_pair(origin, backend=backend)
    b, c, p, lag, _ = KEY[origin[:16]]
    if n is None:
        n = (155*k + 189*m)//45879
    total = 155*k + 189*m - 45878*n
    j = (k - 7*n - 50*total)//189
    i = total-j
    if (k, m) != scale(n, i, j)[:2] or b != int(j != 0) or p != j % 2:
        raise ValueError("input does not match the marked word")
    return i, j, c, age - (15*(j + 16 + 4*b) + lag - 28)


class Report(NamedTuple):
    engine: str
    modified_zero: int
    pulses: int
    marker: int
    tick: int
    site: int
    first: str
    then: str
    returns: tuple


def observe(row, b, bound, *, backend="auto", horizon=96):
    """One unedited forward run. Find the first release and later head operations."""
    start = 28 + 15*(b+62)
    gate = 824+15*b, 111+15*b, 1

    def pin(r, delta=0):
        t = start + 15*r + delta
        return t, t-907+int(delta != 0), 1

    def positions(r):
        t = 61+30*((b+62+r)//2)
        return t, t-951

    def window(r, d):
        t, site = positions(r)
        return t+d, site-5, 10+4*d

    queries = sorted(set([gate] + [pin(r, d) for r in range(bound+1) for d in (0, 5)] +
                         [window(r, d) for r in range(bound+1) for d in range(horizon+1)]))
    engine, values = sample(row, queries, backend)
    cells = dict(zip(queries, values))
    r = next(r for r in range(bound+1) if cells[pin(r)] == "0")
    t, a = positions(r)
    x = [cells[window(r, d)] for d in range(horizon+1)]
    returns = []
    for d, w in enumerate(x[:-4]):
        pos = 0
        while w.startswith("01", pos):
            pos += 2
        if w[pos:pos+4] == "0010":
            if x[d+2][pos:pos+4] != "0000" or x[d+4][pos:pos+2] != "01":
                raise AssertionError("failed double switch")
            returns.append((d, a-4+pos))
    return Report(engine, int(cells[gate]), b+62+r, int(cells[pin(r, 5)]),
                  t, a, x[0][4:8], x[2][4:6], tuple(returns))


def expect(n, i, j, c, report):
    changed = i-int(j != 0)
    pulses = bias(n) + 62 + changed
    t = 61 + 30*(pulses//2)
    s = int(not (pulses % 2 or c))
    want = (int(changed == 0), pulses, c, t, t-951, f"00{s}0", f"0{1-s}")
    if report[1:-1] != want:
        raise AssertionError((report, want))


def read_word(row, t, *, backend="auto"):
    east = row.start+len(row.data)-1+t
    _, [word] = sample(row, [(t, -959, east+960)], backend)
    return trim(word)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="replay four much larger launches")
    args = parser.parse_args()
    n = i = int(args.full)
    for j in range(n+1):
        for c in range(2):
            row = initial(n, i, j, c)
            report = observe(row, bias(n), n)
            expect(n, i, j, c, report)
            w = read_word(row, 31)
            result = decode(w, n=n)
            if result != (i, j, c, 31):
                raise AssertionError(result)
            print(n, i, j, c, report, "recovered", result, flush=True)


if __name__ == "__main__":
    main()
