"""Recover and independently check the eleven-bit address table."""
import argparse
from collections import defaultdict
import re

from research import REPO_ROOT
from research.general.lamp_fifth.lamp_fifth import advance, require


def stored():
    proof = (REPO_ROOT / "Rule30" / "LampSpineTable.lean").read_text()
    packed = int(re.search(r"^def bank : Nat := (0x[0-9a-f]+)$", proof, re.M).group(1), 16)
    return tuple((packed >> (9*i)) & 511 for i in range(2048))


def legal(x):
    return x & 7 in (0, 3, 7)


def members(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit


def forward(x):
    """Return the next word and the sites refreshed on ticks 2 through 8."""
    changed = 0
    v = advance(x, 0, 1)
    for t in range(1, 8):
        w = advance(v, t, t+1)
        changed |= v ^ w
        v = w
    return v, changed


def allowed(x):
    if not x & 1:
        return 1
    if x & 31 == 19:
        return 28
    return sum(k for k in members(508) if (x ^ k) & 31 != 19)


def select(table, x, bit):
    """Both arguments and the output use one-hot masks, site 1 low."""
    require(table[x & 2047] & bit, x, "invalid sender")
    y, changes = forward(x)
    other = advance(x ^ bit)
    candidates = (y ^ other) & changes & table[y & 2047]
    require(candidates, x, "dead end")
    return 1 << (candidates.bit_length()-1)


def verify(table):
    """Try every suffix of length eight, including branches pruned by Lean."""
    require(len(table) == 2048, 0, "table size")
    for w, sites in enumerate(table):
        if not sites:
            continue
        require(legal(w) and not (sites & ~allowed(w)), w, "forbidden sender")
        for x in range(w, 1 << 19, 2048):
            y, changes = forward(x)
            for bit in members(sites):
                before = advance(x ^ bit, 0, 7)
                after = advance(before, 7)
                require(before & 3 == 2 and after & 3 == 3, x, "comparison gate")
                require((y ^ after) & changes & table[y & 2047], x, "no next site")
    for x in range(19, 1 << 19, 32):
        require(table[advance(x) & 2047] == 1, x, "missed register return")
    return sum(s.bit_count() for s in table)


def generate():
    """Prune impossible senders, then discard redundant choices."""
    table = [0]*2048
    for x in range(1 << 19):
        if legal(x):
            y = advance(x) & 2047
            table[y] = allowed(y)
    outgoing = defaultdict(set)
    incoming = defaultdict(set)
    for w, sites in enumerate(table):
        if not sites:
            continue
        for x in range(w, 1 << 19, 2048):
            y, changed = forward(x)
            for bit in members(sites):
                diff = (y ^ advance(x ^ bit)) & changed & 511
                outgoing[w, bit].add((y & 2047, diff))
                incoming[y & 2047].add((w, bit, diff))
    while True:
        old = table[:]
        for w, sites in enumerate(table):
            for bit in members(sites):
                if any(not table[y] & diff for y, diff in outgoing[w, bit]):
                    table[w] ^= bit
        if table == old:
            break
    for j in reversed(range(9)):
        bit = 1 << j
        for w, sites in enumerate(table):
            if not sites & bit or sites == bit:
                continue
            table[w] ^= bit
            if any(not table[w] & diff for x, k, diff in incoming[w] if table[x] & k):
                table[w] |= bit
    return tuple(table)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--generate", action="store_true")
    args = ap.parse_args()
    masks = stored()
    if args.generate and masks != generate():
        raise ValueError("the reconstructed table differs from the Lean bank")
    print(f"Verified {verify(masks)} senders at {sum(bool(x) for x in masks)} addresses.")
