"""Exact power-of-two tap ranks, plus a finite cross-check of the phase counter."""
from research.queue_dial.square.queue_dial_square import INPUTS, code, source
from research.copper.twice.copper_twice import age


def rank(word, tape, k):
    if k <= len(word):
        raise ValueError("requires a command after consuming the input")
    extra = "0" not in tape and age(0, word) <= 1 << k
    r = k + len(tape) + 1 + extra
    elapsed = age(k, tape) - age(0, word)
    if not (1 << r) <= elapsed < (2 << r):
        raise AssertionError("incorrect threshold")
    return r


def strip(initial, r):
    """Replay rank r on a right-moving suffix, low site first."""
    z = initial
    taps = []
    rows = []
    for t in range(2 << r):
        rows.append(z)
        if t and not (t & (t-1)):
            i = (z ^ initial).bit_length()-1
            if i < 0:
                raise ValueError("moving suffix too narrow")
            taps.append(i)
        z ^= (z >> 1) | (z >> 2)
    if z >> taps[-1] != initial >> taps[-1]:
        raise AssertionError("missing return")
    mask = sum(1 << i for i in taps)
    if len(set(x & mask for x in rows)) != len(rows):
        raise AssertionError("missing tap vector")
    return rows, taps, mask


def replay():
    """Check the exact cutoff and all tap vectors on the four Square boards."""
    result = {}
    for w in INPUTS:
        rows, taps, mask = strip(code(w), 10)
        if any((a ^ b).bit_length()-1 != taps[10]
               for a, b in zip(rows, rows[1024:])):
            raise AssertionError("copy above cutoff")
        first = {}
        for t, x in enumerate(rows):
            first[x & mask] = t
        p = source(w)
        for k, (tape, t) in enumerate(p):
            if k > len(w):
                r = rank(w, tape, k)
                i = taps[r]
                if (rows[t] ^ rows[t-(1 << r)]).bit_length()-1 != i:
                    raise AssertionError("incorrect earliest site")
                m = mask >> i << i
                if next(a for a, z in enumerate(rows) if z & m == rows[t] & m) != t:
                    raise AssertionError("missed first match")
        result[w] = len(first)
    return result


if __name__ == "__main__":
    print(replay())
