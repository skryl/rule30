"""Two rotating Queue records report to one stationary fifteen-cell detector."""
from argparse import ArgumentParser
from itertools import product

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import LEFT, MARKER, PAD
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.lane.watch_head_canal_lane import digits
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

PROGRAM = Program(("01", "10"))
SITE, WORD, END = 749, "101000100011111", 8514


def tape(w):
    if not w or set(w)-set("01"):
        raise ValueError("expected one or more binary records")
    return "".join("01" if c == "0" else "10" for c in w)


def turns(w, k):
    start = tape(w)
    for i, (_, data) in enumerate(PROGRAM.states(start, 2*k)):
        if not i % 2:
            yield 2*(age(i, data)-age(0, start)), data[::2]


def fuel(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two binary records")
    return 0xdd0d077ba098970 | a << 53 | b << 50


def install(a, b):
    return Row(digits(MARKER | PAD << 32 | fuel(a, b) << 42, 102), 0, LEFT)


def edits(a, b, p=0, q=0):
    fuel(a, b)
    if p not in (0, 1-a) or q not in (0, 1-b):
        raise ValueError("only generated high contacts can be cut")
    return ((266, 352+b),)*p + ((1330+68*a, 1412+69*a),)*q


def probes(a, b, p=0, q=0):
    z = fuel(a, b)
    if z >> 57 != 6 or walk(z, 2) >> 57 != 6:
        raise AssertionError("wrong header")
    taps = {r: 42+(walk(z, 2 << r)^z).bit_length()-1 for r in range(1, 12, 2)}
    t0, t1, t2, _, t4 = turns(f"{a}{b}", 4)
    if (t0, t1, t2, t4) != ((0, f"{a}{b}"), (266+68*a, f"{b}{1-a}"),
                             (1330+68*a+272*b, f"{1-a}{1-b}"),
                             (28050-1020*a-4080*b, f"{a}{b}")):
        raise AssertionError("wrong Queue dates")
    if (taps[1], taps[3]) != (95, 92):
        raise AssertionError("wrong input taps")
    # The runner samples before applying a same-tick diagnostic edit.
    contacts = {(0, 95, 1): str(a), (0, 92, 1): str(b)}
    for i, (t, w) in ((1, t1), (2, t2), (4, t4)):
        for j, c in enumerate(w):
            if (p and i > 1 and not (b == 0 and i == 2 and j == 1)) or (q and i > 2):
                continue
            site = t+taps[1+2*(i+j)]
            contacts[t, site, 1] = c
            if i in (1, 2) and j == 1 and c == "1" and not (i == 2 and p):
                contacts[t-1, site-1, 1] = "0"
    return contacts


def replay(a, b, p=0, q=0, backend="auto"):
    row = install(a, b)
    cuts = edits(a, b, p, q)
    check = probes(a, b, p, q)
    if any(check[t, site, 1] != "1" for t, site in cuts):
        raise AssertionError("cut off the wrong tap")
    requests = sorted([(t, SITE, len(WORD)) for t in range(END+1)]+list(check))
    engine, rows = sample(row, requests, backend, flips=cuts)
    hits = []
    for entry, word in zip(requests, rows, strict=True):
        if entry in check and word != check[entry]:
            raise AssertionError(("wrong raw tap", entry, word, check[entry]))
        if word == WORD:
            hits.append(entry[0])
    return engine, tuple(hits)


def expected(a, b, p=0, q=0):
    edits(a, b, p, q)
    early = () if a or p else (1235 if b else 966,)
    late = () if b or q else (4787 if a else 4572 if p else 7515,)
    return early+late


def cases():
    return ((a, b, p, q) for a, b, p, q in product((0, 1), repeat=4)
            if a+p <= 1 and b+q <= 1)


def check_tail():
    if WORD in LEFT[::-1]*2:
        raise AssertionError("alarm on the periodic plate")
    if not all(t//11 > SITE+len(WORD)-1+t % 11 for t in range(END, END+11)):
        raise AssertionError("plate has not covered the detector")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast")
    check_tail()
    for job in cases():
        engine, hits = replay(*job, backend=args.backend)
        if hits != expected(*job):
            raise AssertionError((job, hits))
        print(engine, "inputs", *job[:2], "cuts", *job[2:], "hits", hits)


if __name__ == "__main__":
    main()
