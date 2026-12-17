"""A five-cell observer that steers around a genuine copy of its alarm."""
from argparse import ArgumentParser

from research.penta.splice.penta_splice import seed
from research.penta.splice_chime.penta_splice_chime import pair, table, trial

MOVE = 0xA30D4194
PATTERN = 18


def sense(row, cursor):
    """Pure observer. The western cell occupies bit zero of each word."""
    v = (row >> cursor) & 31
    return cursor - ((MOVE >> v) & 1), v == PATTERN


def raw(program, d, count, flip=None, backend="auto", east=""):
    if count < 1 or not program:
        raise ValueError("need a positive operation count and a nonempty period")
    if flip is not None and not 0 <= flip < count:
        raise ValueError("diagnostic outside the replay")
    prefix = [program[i % len(program)] for i in range(count+1)]
    x = seed(prefix, d, backend, east)
    a = int(x.data[::-1], 2)
    j = -5-x.start
    path, hits, heads, probes = [], [], [], []
    for t in range(65*count):
        i, s = divmod(t, 65)
        frame = -27*i-x.start
        if s < 2:
            heads.append((a >> (frame+7-s)) & 1)
        if s == 13:
            if i == flip:
                a ^= 1 << (frame-4)
            p = (a >> (frame-17)) & 1
            c = (a >> (frame-4)) & 1
            mode, b = prefix[i]
            assert p == mode and c == ((heads[2*i] | b) ^ (i == flip))
        if s == 26:
            alias = (a >> (frame-12)) & 31
            assert alias == (18 if p == c else 2)
            assert j-frame == (-14 if not p else -12 if c else -11)
            probes.append((t, j+x.start, p, c, alias))
        assert j >= t
        path.append(j+x.start)
        j, hit = sense(a, j)
        if hit:
            hits.append(t)
        a = (a << 1) ^ (a | (a >> 1))
    assert hits == [t for t, _, p, c, _ in probes if p and c]
    assert j+x.start == -5-27*count
    return hits, heads, probes, path


def verify(program, d, count, backend="auto", east=""):
    hits, heads, probes, path = raw(program, d, count, backend=backend, east=east)
    for stop in [False, True]:
        rules = table(program, stop)
        tape = pair(d)
        end = None
        for i, head in enumerate(heads):
            assert tape and int(tape[0]) == head
            tape = tape[1:]+(rules[i % len(rules)] if head else "")
            if not tape:
                end = i+1
                break
        assert end == (2*(hits[0]//65+1) if stop and hits else None)
    return hits, heads, probes, path


def compare(n, retries, backend="auto"):
    if retries < 1:
        raise ValueError("need a positive number of reports")
    count = 3*(n+retries)
    quiet = [(0, 0), (0, 0), (1, 0)]
    hits, heads, probes, path = verify(trial(n), 0, count, backend)
    before, _, decoys, _ = verify(quiet, 0, count, backend)
    assert before == []
    assert sum(a == PATTERN for *_, a in decoys) == n+retries
    edited, both, changed, _ = raw(quiet, 0, count, 3*n, backend)
    assert hits == edited == [195*k+156 for k in range(n, n+retries)]
    assert both == heads and probes == changed
    return hits, probes, path


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--misses", type=int, default=2)
    parser.add_argument("--reports", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    hits, probes, _ = compare(args.misses, args.reports, args.backend)
    print("  tick   cursor   mode  wire   word at -12   report")
    for t, j, p, c, a in probes:
        print(f"{t:6} {j:8} {p:6} {c:5}       {format(a, '05b')[::-1]}"
              + ("        hit" if t in hits else "        decoy" if a == 18 else ""))
    print("First empty after", 6*(args.misses+1), "tag steps")
    print("Continuing tag reports", hits)


if __name__ == "__main__":
    main()
