"""One-site first race on two generated heads with a data-dependent second read.

The detector itself is the stream processor 'race'. The two moving samples
are used to verify the source interpretation and for optional interventions.
"""
from argparse import ArgumentParser
from itertools import product

from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample
from research.penta.needle.penta_needle import commands


PAIRS = tuple(product(range(2), repeat=2))
READ = 17
ACCEPT = "00010001000"
REJECT = "00010001001"
ZERO = (1, 2, 3, 3, 5, 6, 7, 3, 9, 10, 11, 11, 12)
ONE = (0, 0, 0, 4, 0, 0, 0, 8, 0, 0, 12, 11, 12)
TAPS = (37, 35, 34, 32)


def tick(q, bit):
    return (ONE if int(bit) else ZERO)[q]


def race(column):
    """No start or end appointment. Stop on the first decision."""
    q = 0
    for t, cell in enumerate(column):
        q = tick(q, cell)
        if q >= 11:
            return t, q == 11
    return None


def program(a, b):
    return f"{a}{b}", "1", "1", "001", "1"


def board(a, b):
    # The pin positions are 35 for a and 34 for b.
    return mounted(f"{20:014b}"[::-1]+f"{115+8*a+4*b:07b}"[::-1])


def source(a, b, i=0, j=0):
    """The program is fixed even when a generated head is altered."""
    rules = program(a, b)
    w = "1"
    seen = {}
    k = 0
    while w:
        s = (k % len(rules), w)
        if k > 2:
            if s in seen:
                return False, seen[s], k
            seen[s] = k
        if k == 1 and w != f"{a}{b}":
            raise AssertionError("first write")
        if k == 2 and w != str(b)+"1"*(a ^ i):
            raise AssertionError("second write")
        head = int(w[0]) ^ (i if k == 1 else j if k == 2 else 0)
        w = w[1:]+(rules[s[0]] if head else "")
        k += 1
    return True, None, k


def replay(a, b, i=0, j=0, backend="auto", through=2200):
    """All detector inputs on a true light cone and an independent compact read."""
    x = board(a, b)
    first = (16, 51)
    u = 64 if a ^ i else 32
    second = (u, 34+u)
    edits = [contact for contact, f in ((first, i), (second, j)) if f]
    readings = [(0, 37), (8, 43), (8, 42), first, (48, 80), second]
    queries = sorted(set(readings) | {(t, READ) for t in range(through+1)})
    name, values = sample(x, [(*r, 1) for r in queries], backend, flips=edits)
    observed = {r: int(v) for r, v in zip(queries, values)}
    if [observed[first], observed[second]] != [a, b]:
        raise AssertionError((a, b, i, j, observed[first], observed[second]))

    def read(t, k):
        r = (t, TAPS[k]+t)
        return observed[r] ^ int(r in edits)

    writer = commands(program(a, b), 1, read)
    opening = [next(writer) for _ in range(3)]
    if [(t, e, h) for _, t, e, h, _ in opening] != [
            (0, 1, 1), (16, 3, a ^ i), (u, 3+(a ^ i), b ^ j)]:
        raise AssertionError(opening)

    column = "".join(str(observed[t, READ]) for t in range(through+1))
    found = race(column)
    literal = [(t+10, wins) for wins, word in [(True, ACCEPT), (False, REJECT)]
               if (t := column.find(word)) >= 0]
    if found is None or found != min(literal) or found[1] != source(a, b, i, j)[0]:
        raise AssertionError((a, b, i, j, found, literal))
    return name, second, found, column


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a, b in PAIRS:
        for i, j in PAIRS:
            name, visit, (time, active), signal = replay(a, b, i, j, args.backend)
            alias = signal.find(ACCEPT)
            print(name, f"program={a}{b}", f"edits={i}{j}", "B", visit,
                  "accept" if active else "reject", time,
                  "bare positive", None if alias < 0 else alias+10)
