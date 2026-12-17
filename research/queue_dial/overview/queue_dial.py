"""Five vertical samples ending on a generated Binary Queue head.

The observer reads site zero every tick. The source loop, inverse construction
and the edit at contact are separate checks, never part of the observer.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, WALL
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

GUARD = "11011"
WALL_SITE = -492
RAY = -17
HEADER = -12
TABLE = ("10", "")


def rewind(more):
    """Backsolve the two synchronized patches with a common wall at contact."""
    # In the moving frame rays at and above -17 close to the east. The
    # 17th row is fixed there by this six-bit seed. Set the region farther
    # west to the Canal medium at phase five. Recover the initial west by
    # left permutivity, one complete row at a time.
    seed = 46 + int(more)
    west = WALL_SITE
    row = {i: (COLUMNS[-i] >> 5) & 1 for i in range(west+17, 0)}
    for t in reversed(range(17)):
        ray = RAY+t
        z = walk(seed, t)
        old = {i: (z >> (i-ray)) & 1 for i in range(ray, HEADER+t+1)}
        for i in range(ray-1, west+t, -1):
            old[i] = row[i+1] ^ (old[i+1] | old[i+2])
        row = old
    return sum(v << (i-west-1) for i, v in row.items())


def install(word, prepared=False):
    if word not in ("1", "10"):
        raise ValueError("expected 1 or 10")
    if prepared:
        z = rewind(word == "10")
    else:
        z = rewind(True) ^ (int(word == "1") << (RAY-WALL_SITE-1))
    return Row(f"{z:b}"[::-1], WALL_SITE+1, WALL)


def source(word):
    """Command starts until exhaustion or a repeated phase and tape."""
    if word not in ("1", "10"):
        raise ValueError("expected 1 or 10")
    initial = age(0, word)
    seen = set()
    i = 0
    while word and (i % 2, word) not in seen:
        phase = i % 2
        seen.add((phase, word))
        yield age(i, word)-initial, phase, word
        word = word[1:] + (TABLE[phase] if word[0] == "1" else "")
        i += 1


def trace(word, through, prepared=False, clear=False, backend="auto"):
    """Raw site zero. A diagnostic clear is applied before that tick's read."""
    if through < 0:
        raise ValueError("negative horizon")
    if clear and word != "1":
        raise ValueError("no generated one to clear")
    row = install(word, prepared)
    windows = [(t, 0, 1) for t in range(through+1)]
    name, bits = sample(row, windows, backend, flip=(17, 0) if clear else None)
    # orbits.sample records a changed cell before the diagnostic flip.
    if clear and through >= 17:
        if bits[17] != "1":
            raise AssertionError("missing generated one")
        bits[17] = "0"
    return name, "".join(bits)


def alarm(bits):
    """Earliest final tick, counting the first sample as tick zero."""
    start = bits.find(GUARD)
    return start+len(GUARD)-1 if start >= 0 else None


def check(through=4096, backend="auto"):
    if through < 33:
        raise ValueError("include both first commands")
    name, live = trace("10", through, backend=backend)
    if alarm(live) is not None or any(
            int(live[t]) != ((CLOCK >> ((t+1) % 13)) & 1)
            for t in range(17, through+1)):
        raise AssertionError("live column")
    for prepared in (False, True):
        _, hit = trace("1", through, prepared, backend=backend)
        if hit[:17] != live[:17] or alarm(hit) != 17 or hit[14:18] != live[16:20]:
            raise AssertionError("first guard or four-bit alias")
        for w in ("1", "10"):
            t, phase, tape = list(source(w))[1]
            _, samples = sample(install(w, prepared), [(t, t+RAY, 1), (t, t+HEADER, 2)], backend)
            if phase != 1 or samples != [tape[0], TABLE[0]]:
                raise AssertionError("head or header")
    _, changed = trace("1", through, True, True, backend)
    if changed != live:
        raise AssertionError("synchronized edit")
    return name


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=4096)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    runner = check(args.through, args.backend)
    print(f"{runner} through tick {args.through}, first 11011 on 1 ends at 17, "
          "none on 10 or the synchronized diagnostic clear")
