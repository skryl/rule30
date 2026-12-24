"""Replay target writes and the subsequent memory operations of a quartet."""

from argparse import ArgumentParser
from itertools import combinations, product

from research.coupler.stripe_quartet.coupler_stripe_quartet import bank, single
from research.general.orbits.orbits import sample


def watch(row, start, tap, ticks, backend):
    """Sample the four consecutive sites u, v, target and memory through two extra ticks."""
    windows = [(t, tap+6-t, 4) for t in range(start, start+ticks+2)]
    engine, samples = sample(row, windows, backend)
    data = [tuple(map(int, word)) for word in samples]
    for t, (state, after) in enumerate(zip(data, data[1:]), start):
        u, v, old, cell = state
        if after[2:] != (u ^ (v | old), v ^ (old | cell)):
            raise AssertionError(("wrong write", t, state, after))
    return engine, data


def signature(data, count):
    target = [frame[2] for frame in data]
    raw = "".join(str(x) for x in target[:count])
    changes = "".join(str(x ^ y) for x, y in zip(target[:count], target[1:]))
    return raw, changes


def split(x, y, window):
    """Inspect two actual traces. Check every complete window for both transitions."""
    if len(x) != len(y) or len(x) < window+2:
        raise ValueError("incompatible or short traces")
    latest = [None]*2
    splits = []
    for i in range(len(x)-2):
        old = x[i][2] ^ y[i][2]
        new = x[i+1][2] ^ y[i+1][2]
        if old != new:
            latest[old] = i
            if not old:
                if x[i][:2] == y[i][:2]:
                    raise AssertionError(("same command at split", i))
                # At i+1 the first answer selects an overwrite at one memory
                # and an invertible function at the other, acting by tick i+2.
                overwrite, retain = (x, y) if x[i+1][2] else (y, x)
                if overwrite[i+2][3] != 1-overwrite[i+1][1]:
                    raise AssertionError(("wrong overwrite", i))
                if retain[i+2][3] != (retain[i+1][1] ^ retain[i+1][3]):
                    raise AssertionError(("wrong retained value", i))
                splits.append(i)
        if i+1 >= window and (None in latest or min(latest) <= i-window):
            raise AssertionError(("missed split or merge", i, window, latest))
    return tuple(splits)


def loaded(n=1, backend="auto"):
    """Run every assignment of a small register, with one common relative date."""
    p = 4 << n
    traces = {}
    for word in product((0, 1), repeat=n+1):
        row, s, k, _, _ = bank.direct(word[-1], word[:-1])
        _, trace = watch(row, s, k, 8*(2*p+20)+4*p+24, backend)
        traces[word] = trace
    for a, b in combinations(traces, 2):
        x, y = traces[a], traces[b]
        if a[:-1] == b[:-1]:
            split(x, y, 24)
        split(x[8*(2*p+20):], y[8*(2*p+20):], 2*p)
    results = {w: signature(x[8*(2*p+20):], 2*p) for w, x in traces.items()}
    if any(len(set(keys)) != len(results) for keys in zip(*results.values())):
        raise AssertionError("distinct programs have the same signature")
    return results


def cascade(kind="pin", backend="auto", separation=0):
    cases = []
    for bit in (0, 1):
        if kind == "pin":
            case = bank.direct(bit, separation=separation)
        elif kind == "compare":
            case = bank.comparison(2-bit, 1+bit, separation=separation, backend=backend)
        else:
            raise ValueError("expected pin or compare")
        cases.append(case)
    a, b = cases
    if a[1:3] != b[1:3] or a[2] != 30:
        raise AssertionError("unexpected load")
    if kind == "pin":
        left, right = a[0], b[0]
        if (left.start, left.left, left.right, len(left.data)) != (
            right.start, right.left, right.right, len(right.data)
        ) or [i for i, (u, v) in enumerate(zip(left.data, right.data), left.start)
              if u != v] != [a[4]]:
            raise AssertionError("expected one changed initial cell")
    reports = []
    for tap, start, window in ((30, a[1], 24), (118, a[1]+1929, 16)):
        engine, x = watch(a[0], start, tap, 3*window, backend)
        _, y = watch(b[0], start, tap, 3*window, backend)
        dates = tuple(start+i for i in split(x, y, window))
        reports.append((engine, tap+8, start, dates))
    return reports


def offset(p, d, backend="auto"):
    if d < 0 or d % (2*p) == 0:
        raise ValueError("displacement must distinguish the full period")
    row, s, k, _ = single(p)
    start = s+8*(2*p+20)
    engine, trace = watch(row, start, k, 4*p+d, backend)
    dates = split(trace[:-d], trace[d:], 2*p)
    return engine, k+8, tuple((start+i, start+i+d) for i in dates)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", choices=("pin", "compare", "word", "single"),
                        default="pin", nargs="?")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.source == "word":
        for word, (target, delta) in loaded(1, args.backend).items():
            print("".join(map(str, word)), target, delta)
    elif args.source == "single":
        for p in (2, 4, 8):
            engine, k, pairs = offset(p, 2, args.backend)
            print(f"{engine}  target {k}  first split {pairs[0]}")
    else:
        for engine, k, start, dates in cascade(args.source, args.backend):
            print(f"{engine}  target {k}  sampled from {start}  first splits {dates[:3]}")


if __name__ == "__main__":
    main()
