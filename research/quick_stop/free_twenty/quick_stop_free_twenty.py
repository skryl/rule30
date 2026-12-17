"""Rule 30 obstruction to recovering period eleven at site 20."""
from research import REPO_ROOT
from functools import lru_cache
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED, pack
from research.quick_stop.free.quick_stop_free import LATE, install, verify
from research.quick_stop.free_lead.quick_stop_free_lead import RIGHT, monitor


@lru_cache(None)
def blocks(dual):
    """One always masks the next cell. Otherwise a high to its east persists."""
    alphabet = (0, 1, 2, 4, 6) if dual else (0, 1, 2)
    k = 3 if dual else 5
    return tuple(w for w in product(alphabet, repeat=k)
                 if all(a == 1 or b == 1 or a & b == a for a, b in zip(w, w[1:])))


def planes(dual):
    bits = 3 if dual else 2
    return tuple(pack(1, (w[i] >> j & 1 for w in blocks(dual)))
                 for i in range(len(blocks(dual)[0])) for j in range(bits))


def addresses(dual):
    bits = 3 if dual else 2
    lookup = {pack(bits, row): j for j, row in enumerate(blocks(dual))}
    return pack(6 if dual else 8, (lookup.get(k, 0) for k in range(512 if dual else 1024)))


def evaluate():
    """In parallel, each bit carries one candidate for the first 17 ticks."""
    n = 63*63*144
    mask = (1 << n)-1
    wall = []
    east = []
    more = []
    for start, tag in ((0, True), (3, True), (6, False)):
        rows = [wall, east, more] if tag else [wall, east]
        w = 1 if not start else 63 if tag else 63**2
        masks = planes(tag)
        for i, bits in enumerate(masks):
            if w > 1:
                bits = pack(w, ((1 << w)-1 if bits >> k & 1 else 0 for k in range(len(blocks(tag)))))
            size = w*len(blocks(tag))
            bits *= mask//((1 << size)-1)
            rows[i % len(rows)].append(bits)
    board = wall*5
    states = [board[:18]]
    states.append([board[t+1] ^ (board[t] | b) for t, b in enumerate(east+more)])
    for step in range(2, 18):
        a, b = states[-1], states[-2]
        states.append([a[t+1] ^ (a[t] | b[t]) for t in range(len(a)-1)])
    rows = [[v[0] for v in states]]
    for t in range(46):
        prev = rows[-1]
        a = prev + [mask if 0x7fa >> (t % 11) & 1 else 0]
        rows.append([board[t+1]]+[a[i+1] ^ (a[i] | a[i-1]) for i in range(1, 18)])
    good = mask
    for t in range(46):
        a, b, c = board[t:t+3]
        x, y = rows[t][1], rows[t+1][1]
        bad = (a & ~(x ^ b)) | (~a & ~b & x & ~(y ^ c))
        good &= ~bad
        yield good.bit_count()


def validate():
    """Rebuild the candidate tables and verify rejection on every bit."""
    source = (REPO_ROOT.joinpath("Rule30") / "QuickStopFreeTwentyTable.lean").read_text()
    for dual, word in ((True, "trip"), (False, "five")):
        lines = [f"def {word} : Nat → Nat"]
        lines += [f"  | {j} => 0x{bits:x}" for j, bits in enumerate(planes(dual))]
        assert "\n".join(lines) in source
        assert f"def {word}Index (z : Nat) := (0x{addresses(dual):x} >>> " in source
    assert len(blocks(True)) == 63 and len(blocks(False)) == 144
    assert "(0x7fa:Nat)" in source
    counts = tuple(evaluate())
    assert counts[0] == 63*63*144 and counts[-1] == 0
    return counts


@dataclass(frozen=True)
class Record:
    warning: int | None
    site3: int | None
    maximum: int | None
    bound: int | None


def replay(z=LATE, cycles=160, backend="auto"):
    """Check every site 20 sample on one exact finite orbit."""
    if cycles < 1:
        raise ValueError("expected a positive cycle count")
    n = 11*cycles
    engine, rows = sample(install(z), [(t, 0, 28) for t in range(n)], backend)
    base = verify(engine, rows)
    word, lead, future = monitor(rows)
    trace = "".join(row[20] for row in rows)
    if lead is None:
        assert trace == RIGHT*cycles
        return Record(None, None, None, None)
    assert all(v == RIGHT[t % 11] for t, v in enumerate(trace[:lead]))
    assert trace[lead] != RIGHT[lead % 11]
    bound = 80 if word == "11100" else 88
    for s in range(future+5, n):
        assert int(rows[s][2]) == 0x7fa >> ((s-future-5) % 11) & 1
    maximum = 0
    current = min(11, n-lead)
    for t in range(lead+11, n):
        current = current+1 if trace[t] == trace[t-11] else 11
        maximum = max(maximum, current)
        assert current < bound
        if t >= future+5+57:
            assert current < 58
    return Record(lead, base.stop, max(current, maximum), bound)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda s: int(s, 0), default=LATE)
    parser.add_argument("--neutral", action="store_true")
    parser.add_argument("--cycles", type=int, default=160)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--validate", action="store_true")
    args = parser.parse_args()
    if args.validate:
        counts = validate()
        print("Surviving candidates after each check", *counts)
    print(replay(SEED if args.neutral else args.seed, args.cycles, args.backend))


if __name__ == "__main__":
    main()
