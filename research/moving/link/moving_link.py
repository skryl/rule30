"""Can a silent lock become the interior of a new Canal link?"""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, SAFE, tick

# Increasing site order, with the origin repeated to permit wraparound.
MEDIUM = "".join(str(COLUMNS[-i] & 1) for i in range(533))*2


def locks():
    """Rebuild the closed sets of eleven eastern cells from phase zero."""
    possible = SAFE
    for p in range(13):
        for z in sorted(possible):
            yield p, z
        possible = {tick(z | b << 11, CLOCK >> p & 1) % 2048
                    for z in possible for b in (0, 1)}
    if not possible <= SAFE:
        raise AssertionError("open lock table")


def sharp():
    """Find all twelve witnesses by increasing phase, word, offset."""
    examples = [None]*12
    longest = -1
    for p, z in locks():
        # The bank covers [-11,11]. The locked word occupies [1,11].
        bank = ("".join(str(COLUMNS[i] >> p & 1) for i in range(11, -1, -1)) +
                f"{z:011b}"[::-1])
        if bank[8:21] in MEDIUM:
            raise AssertionError((p, z, "alignment"))
        for j in range(12):
            a = MEDIUM.find(bank[11-j:23-j])
            if a >= 0 and examples[j] is None:
                examples[j] = (p, z, a)
        length = next((i for i in range(11)
                       if (COLUMNS[-1-i] >> p & 1) != (z >> i & 1)), 11)
        longest = max(length, longest)
    if None in examples or longest != 7:
        raise AssertionError((examples, longest))
    return tuple(examples)


def replay(p, z, backend="auto", tail="0"):
    """An ordinary orbit, including the proposed next station at site 41."""
    west = "".join(str(c >> p & 1) for c in COLUMNS)
    row = Row(f"{z:011b}"[::-1], 1, west, tail)
    name, windows = sample(row, [(t, -3, 45) for t in range(78)], backend)
    missed = []
    for t, x in enumerate(windows):
        if x[3] != str(CLOCK >> ((p+t) % 13) & 1) or x[3:5] == "01":
            raise AssertionError((p, z, t, "lock"))
        if x[:13] in MEDIUM:
            raise AssertionError((p, z, t, "match"))
        if x[-1] != str(CLOCK >> ((p+t+12) % 13) & 1):
            missed.append(t)
    if not missed:
        raise AssertionError((p, z, "next clock"))
    return name, missed[0]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("12-site witnesses", sharp())
    results = [replay(p, z, args.backend) for p, z in locks()]
    print(results[0][0], len(results), "orbits on a zero eastern tail")
