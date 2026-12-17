"""Rearm a fixed 19-cell alarm on an 83-site installation of Encore's sender."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import LEFT, PAD
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.encore.watch_head_canal_encore import (
    CONTACTS, FLAG, MARKER, MODES, Q, TAPS, TIMES, WORDS, changes, commands, digits, seed, trials,
)

SITE, WORD = 2162, "0100101010110010101"
END = 11*(SITE+len(WORD)+10)
EARLY, LATE = 3360, {"direct": 22439, "miss": 21436}


def install(mode, a):
    return Row(digits(MARKER | PAD << 32 | seed(mode, a) << 42, 83), 0, LEFT)


def edits(mode, a, edit=None):
    if isinstance(edit, str) and edit.startswith("first:"):
        word = edit[6:]
        if mode != "direct" or a != 1 or word not in WORDS:
            raise ValueError("expected a four-bit replacement of the first direct flag")
        return tuple((358, 42+358+j) for j, bit, old in zip(TAPS[2:6], word, FLAG) if bit != old)
    return tuple((t, j-Q+42) for t, j in changes(mode, a, edit))


def cases():
    for mode in MODES:
        yield from trials(mode)
    for word in WORDS:
        if word != FLAG:
            yield "direct", 1, "first:"+word


@lru_cache(maxsize=1)
def probes():
    return sorted([(t, SITE, len(WORD)) for t in range(END+1)]+
                  [(t, 42+t+j, 1) for t in TIMES for j in TAPS])


def replay(mode, a, edit=None, backend="auto"):
    """Replay all ordinary ticks through the steering front's passage."""
    row = install(mode, a)
    flips = edits(mode, a, edit)
    requests = probes()
    engine, rows = sample(row, requests, backend, flips=flips)
    hits = []
    for (t, site, width), word in zip(requests, rows, strict=True):
        if width == 1:
            if not flips or t <= flips[0][0]:
                k = TAPS.index(site-42-t)
                if word != CONTACTS[mode, a][TIMES.index(t)][k]:
                    raise AssertionError(("wrong raw tap", t, k, word))
        elif word == WORD:
            hits.append(t)
    return engine, tuple(hits)


def expected(mode, a, edit=None):
    edits(mode, a, edit)
    if not a or edit in ("mark", "read"):
        return ()
    if edit and edit.startswith("first:"):
        if edit != "first:"+FLAG:
            return ()
        edit = None
    early = (EARLY,) if mode == "direct" else ()
    return early + ((LATE[mode],) if edit in (None, FLAG) else ())


def check_tail():
    """No rotation of the 137-cell plate contains the alarm word."""
    if WORD in (LEFT[::-1]*2):
        raise AssertionError("alarm on the periodic plate")
    if not all(t//11 > SITE+len(WORD)-1+t % 11 for t in range(END, END+11)):
        raise AssertionError("plate has not yet covered the detector")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = p.parse_args()
    if not EXE.is_file():
        p.error("run make orbit_fast")
    check_tail()
    for mode in MODES:
        print(mode, commands(mode))
    for job in cases():
        engine, hits = replay(*job, backend=args.backend)
        if hits != expected(*job):
            raise AssertionError((job, hits))
        print(*job, engine, hits, flush=True)


if __name__ == "__main__":
    main()
