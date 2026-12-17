"""Drift, a one-cell report transmitter for the Penta mirror.

The outgoing data line is an ordinary Rule 30 orbit between admissions.
The two launch gates always see the current computing bit. This replay
supplies an adversarial synthetic trace and models the remaining auxiliary
westward shift by its straight characteristics.
"""
from argparse import ArgumentParser

from research.penta.mirror.penta_mirror import Hit, P
from research.penta.mirror_roll.penta_mirror_roll import MASK, PHASES, TAGS, base, place, sensor

WAKE = 108780566
PERIOD = 34*P


def clocks():
    wide, short = 0x1C6E7884F7B29436BC54BAB4D4, 0x1C6E7884F52E
    for _ in range(17):
        yield wide, short
        a = wide | (wide << 102)
        c = short | (wide << 46)
        wide = (a ^ ((a >> 1) | (a >> 2))) % (1 << 102)
        short = (c ^ ((c >> 1) | (c >> 2))) % (1 << 46)


BRIDGE = tuple(clocks())


def position(u):
    n, r = divmod(u-8, 2*P)
    if r < P+1:
        return 2*n, r
    return 2*n+1, r-P-1


def piece(k, b, t, j):
    """Width, chunk, adjacent eastern chunk, offset from the right edge."""
    p = (t+1-(P*k+8)) % 17
    w, s = BRIDGE[p]
    blank = PHASES[0][p]
    if j < 26:
        return 26, PHASES[b][p], PHASES[1][p], j
    if j < 52:
        return 26, blank, PHASES[b][p], j-26
    start = 69160-104*(k % 2)
    if j < start:
        return 26, blank, blank, j % 26
    end = P+1-2*(k % 2)
    if j < end-72:
        return 102, w, blank if j < start+102 else w, (j-start) % 102
    if j < end-26:
        return 46, s, w, j-(end-72)
    return 26, PHASES[1][(p+10) % 17], s, j-(end-26)


def window(t, i, records):
    k, j = position(t-i)
    width, z, east, r = piece(k, k in records, t, j)
    return ((z | (east << width)) >> (width-1-r)) & MASK


def stock(i):
    return window(0, i, ()) & 1


def source(bits, t):
    k, p = divmod(t, P)
    return int(bits[k]) ^ int(p != 8) if k < len(bits) else 1


def admissions(bits, end):
    """Every tick at both actuator sites, using the checked chunk formulas."""
    records, contacts = set(), []
    for t in range(end+1):
        for i in (-1, 0):
            if window(t, i, records) == WAKE:
                b = source(bits, t)
                contacts.append((t, i, b))
                if b:
                    records.add(position(t-i)[0])
    return records, contacts


def direct(bits, end, samples):
    """Ordinary Rule 30 on a full finite cone, with just the two local gates."""
    lo = -1-end
    hi = max([26+end] + [i+t for t, i in samples])
    z = int("".join(str(stock(i)) for i in range(hi, lo-1, -1)), 2)
    todo = {}
    for t, i in samples:
        todo.setdefault(t, []).append(i)
    contacts, values = [], {}
    for t in range(end+1):
        a = lo+t
        for i in todo.get(t, ()):
            values[t, i] = (z >> (i-a)) & 1
        near = z >> (-1-a)
        for i in (-1, 0):
            if ((near >> (i+1)) & MASK) == WAKE:
                b = source(bits, t)
                contacts.append((t, i, b))
                z |= b << (i-a)
        z ^= (z >> 1) | (z >> 2)
    return contacts, values


def replay(D, N, bits):
    if D < 2 or D % 2 or N < 1 or not bits or set(bits) - {"0", "1"}:
        raise ValueError("need even D >= 2, positive N and a nonempty bit string")
    end = P*D*(N+len(bits)-1)
    records, contacts = admissions(bits, end)
    hits = []
    k = 0
    while (i := place(D, N, k)) <= end:
        y = base(D, N, i)
        polarity = PHASES[0][(i+1+k % 2) % 17] >> 25
        for t in range(end-i+1):
            if sensor(y, t) in TAGS:
                raw = window(t, i, {j for j in records if P*j+8 < t}) & 1
                hits.append(Hit(t, i, t-i-k % 2, raw ^ polarity, t+i))
        k += 1
    return contacts, sorted(hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="11001")
    parser.add_argument("--raw", action="store_true", help="direct cone through first panel")
    args = parser.parse_args()
    contacts, hits = replay(2, 1, args.bits)
    print("Gates through last requested emission", contacts[:len(args.bits)])
    for hit in hits:
        print(hit)
    if args.raw:
        first = hits[0]
        print("Direct cone", direct(args.bits, first.tick+20, [(first.tick, first.offset)]))
