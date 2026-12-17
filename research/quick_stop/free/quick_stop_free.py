"""An autonomous Rule 30 oscillator with a seven-cell trigger."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY, PRELUDE, SEED, TAIL, cover, pack, successors
from research.general.rule30.rule30 import Row

LATE = 0x21A5A8E
ARMED = 0xA5A8E
HITS = frozenset((0, 8, 14, 18, 22, 24, 30))
FAST = 0x282828A8282828A8282828A8282828A8
SLOW = 0x11001100110001001100110011000100
SIGNS = ("10001", "11011", "00000")


def choose(value):
    """Return 0 for a reset or the delay in cycles to a five-cell hit."""
    if not 0 <= value < 128:
        raise ValueError("expected seven bits")
    if FAST >> value & 1:
        return 2
    return 3 if SLOW >> value & 1 else 0


def install(z=LATE, tail="0"):
    """Bit zero of z is physical site 1. The west is identical on all inputs."""
    if z < 0 or z % (1 << 20) != ARMED:
        raise ValueError("the low twenty bits must be 0xa5a8e")
    return Row(PRELUDE[::-1] + f"{z:020b}"[::-1], 1-len(PRELUDE), TAIL, tail)


def encode(bits):
    """One initial inversion at site 21+j for each high input j."""
    if any(b not in "01" for b in bits):
        raise ValueError("expected binary input")
    z = SEED ^ (int(bits[::-1] or "0", 2) << 20)
    return Row(PRELUDE[::-1]+format(z, f"0{35+len(bits)}b")[::-1], 1-len(PRELUDE), TAIL)


def _table(words, widths):
    yield widths[0], words, None
    w = widths[0]
    for t, d in enumerate(widths[1:]):
        phase = t % 11
        c = 0x1A >> phase & 1
        if not c:
            assert all(x & 1 == (0x7C3 >> phase & 1) for x in words)
        images = list(successors(words, w, c, d))
        words = set(images)
        indices = {v: i for i, v in enumerate(sorted(words))}
        yield d, words, pack(7, (indices[x] for x in images))
        w = d


def receiver(positive):
    words = {29 + (v << 7) for v in range(128) if (v % 32 in HITS) == positive}
    widths = (14, 13, 12) + ((11,)*21 + (8,)*10 if positive else (11,)*8 + (7,))
    return tuple(_table(words, widths))


WIDTHS = {
    0: (28, 26, 25, 24, 23, 23, 23, 22, 22, 21, 21, 21),
    2: (28, 25, 24, 23, 22, 22, 21, 21, 21, 21, 21, 21,
        19, 18, 17, 16, 15, 14, 13, 12, 12, 12, 12),
    3: (28, 26, 26, 26, 25, 24, 24, 24, 23, 23, 23, 22,
        21, 20, 19, 19, 19, 18, 18, 17, 16, 16, 16,
        15, 15, 15, 15, 15, 14, 13, 12, 12, 12, 12),
}


def sender(delay):
    words = {0x14B51D + (v << 21) for v in range(128) if choose(v) == delay}
    return tuple(_table(words, WIDTHS[delay]))


def validate():
    """Reconstruct the route indices and finite words of both Lean tables."""
    root = REPO_ROOT / "Rule30"
    for part, cases in (("", {b: receiver(b) for b in (False, True)}),
                        ("Port", {n: sender(n) for n in (0, 2, 3)})):
        text = (root / f"QuickStopFree{part}Table.lean").read_text()
        labels = {}
        for b, layers in cases.items():
            label = str(b).lower()
            for t, (w, words, route) in enumerate(layers):
                data = pack(35, sorted(words))
                assert f"  | {label}, {t} => ⟨{w},{len(words)},{hex(data)}⟩" in text
                if t:
                    assert f"  | {label}, {t-1} => {hex(route)}" in text
                else:
                    for j, z in enumerate(sorted(words)):
                        labels[z >> (21 if part else 7)] = j
            last = layers[-1][1]
            if part:
                assert last == ({0x91D} if b else {0x14B51D})
            else:
                assert last == ({1+2*x for x in cover(True)[0][1]} if b else {29})
        assert hex(pack(7, (labels[i] for i in range(128)))) in text
        constants = (FAST, SLOW) if part else (sum(1 << i for i in HITS),)
        for c in constants:
            assert f"({hex(c)}:Nat).testBit" in text


@dataclass(frozen=True)
class Result:
    backend: str
    through: int
    trials: int
    distinct_misses: int
    launch: int | None
    operand: int | None
    delay: int
    stop: int | None
    reports: tuple[int, ...]


def raw(x, cycles, backend="auto", edit=None):
    """Apply the optional site-22 inversion just before reading its operand."""
    if cycles < 1 or edit is not None and not 0 <= edit < cycles:
        raise ValueError("invalid cycle count or intervention")
    windows = [(t, 0, 28) for t in range(11*cycles)]
    flip = (11*edit, 22) if edit is not None else None
    engine, rows = sample(x, windows, backend, flip=flip)
    # orbits.sample returns each tick's observation before a diagnostic flip.
    if edit is not None:
        t = 11*edit
        row = rows[t]
        rows[t] = row[:22] + str(1-int(row[22])) + row[23:]
    return engine, rows


def operands(rows):
    """Read a trial directly from its current row until the first signal."""
    for row in rows[::11]:
        assert int(row[:21][::-1], 2) == 0x14B51D
        v = int(row[21:28][::-1], 2)
        yield v
        if choose(v):
            break


def verify(engine, rows):
    """Check the trial input, the downstream coincidence and every clock tick."""
    if not rows or len(rows) % 11:
        raise ValueError("expected whole cycles")
    n = len(rows)
    values = list(operands(rows))
    delay = choose(values[-1])
    launch = len(values)-1 if delay else None
    trigger = launch + delay if delay else None
    expected = 11*trigger+10 if delay else None
    for k, row in enumerate(rows[::11]):
        if trigger is not None and k > trigger:
            break
        active = k == trigger
        assert int(row[:7][::-1], 2) == 29
        assert (int(row[7:12][::-1], 2) in HITS) == active
        assert int(rows[11*k+9][4]) == active
        assert int(rows[11*k+10][3]) == active
    beat = "".join(row[3] for row in rows)
    stop = next((i for i, b in enumerate(beat) if b != EARLY[i % 11]), None)
    assert stop == (expected if expected is not None and expected < n else None)
    assert tuple(t for t in range(4, n) if beat[t-4:t+1] == "11101") == (
        (stop,) if stop is not None else ())
    if stop is not None:
        assert beat[stop] == "1" and beat[stop-11] == "0"
        assert all(beat[t:t+34] != beat[t+11:t+45] for t in range(stop, n-44))
    signs = tuple(t for t, row in enumerate(rows) if row[:5] in SIGNS)
    wanted = () if expected is None else tuple(
        t for t in (expected-1, expected, expected+3) if t < n)
    assert signs == wanted
    assert tuple(rows[t][:5] for t in signs) == SIGNS[:len(signs)]
    return Result(engine, n-1, len(values), len(set(values[:-1] if delay else values)),
                  launch, values[-1] if delay else None, delay, stop, signs)


def replay(z=LATE, cycles=160, *, edit=None, backend="auto"):
    return verify(*raw(install(z), cycles, backend, edit))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda s: int(s, 0), default=LATE)
    parser.add_argument("--neutral", action="store_true")
    parser.add_argument("--cycles", type=int, default=160)
    parser.add_argument("--edit", type=int, help="invert site 22 at this trial index")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--show-inputs", action="store_true")
    args = parser.parse_args()
    validate()
    x = install(SEED if args.neutral else args.seed)
    engine, rows = raw(x, args.cycles, args.backend, args.edit)
    if args.show_inputs:
        print(" ".join(str(s) for s in operands(rows)))
    print(verify(engine, rows))


if __name__ == "__main__":
    main()
