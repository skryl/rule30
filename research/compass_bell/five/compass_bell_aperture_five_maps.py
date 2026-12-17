"""Generate the equal-time five-state catalog and replay isolated packets."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_bell.five.compass_bell_aperture_five import STEPS, TEXT, WORDS, bits, crossing
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch.store.watch_store import _back

ALPHABET = "pqrm"
ACTION = dict(p=(1, 0, 3, 2, 4), q=(1, 2, 3, 0, 4),
              r=(3, 4, 1, 0, 2), m=(0, 1, 0, 3, 4))
CONTROL = {**STEPS, "m": (4, 258257355374511)}
RAW = tuple(WORDS[j] for j in (1, 4, 2, 3, 0))
IDENTITY = tuple(range(5))


@lru_cache(maxsize=1)
def catalog():
    """Keep the first script seen for each (length, crossings, function)."""
    groups = {0: {IDENTITY: ""}}
    for k in range(15):
        new = {}
        for count, group in groups.items():
            targets = []
            for a in ALPHABET:
                jumps = count+21+CONTROL[a][0]
                if jumps+24*(14-k) <= 370 <= jumps+27*(14-k):
                    targets.append((a, ACTION[a], new.setdefault(jumps, {})))
            for f, prefix in group.items():
                for a, g, bucket in targets:
                    bucket.setdefault(tuple(g[i] for i in f), prefix+a)
        groups = new
    if len(groups[370]) != 3125:
        raise AssertionError("incomplete catalog")
    return groups[370]


def rows():
    """Pack each sequence of 25 scripts into a 750-bit row."""
    data = [0]*125
    for f, letters in catalog().items():
        index = sum(j*5**k for k, j in enumerate(f))
        code = sum(ALPHABET.index(a) << (2*k) for k, a in enumerate(letters))
        data[index//25] |= code << (30*(index%25))
    return ",\n".join("  "+hex(r) for r in data)


def isolate(f, backend="auto"):
    """Check all five register states with an adversarial high extension."""
    parts = []
    for a in catalog()[tuple(f)]:
        d, pulses = CONTROL[a]
        parts.extend([crossing(d, bits(pulses, 48)), crossing(21)])
    size = 11820+4440+1
    left = bytes(size)
    for head, pulses in reversed(parts):
        left = (head+_back(left, pulses))[:size]
    cells = left[::-1].translate(TEXT).decode()
    results = []
    for i in range(5):
        row = Row(cells+f"{RAW[i]:0112b}"[::-1]+"01101", -11820, "0", "1")
        _, (word,) = sample(row, [(11820, 1, 112)], backend)
        results.append(RAW.index(int(word[::-1], 2)))
    if tuple(f) != tuple(results):
        raise AssertionError((f, results))
    return tuple(results)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("map", nargs="?", help="five digits in 0..4, e.g. 01324")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.map:
        function = tuple(map(int, args.map))
        if len(function) != 5 or max(function) > 4:
            parser.error("expected five digits in 0..4")
        print(catalog()[function], isolate(function, args.backend))
    else:
        print(rows())
