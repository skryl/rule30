"""The fourth eastern site can deliver a low on either of two slots."""
from research.coupler.overview.coupler import install, successors
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS

WALL = "".join(str(c >> 11 & 1) for c in COLUMNS)
SEEDS = (0x1316, 0xF316)


def low(phase):
    return sum((COLUMNS[-i] >> phase & 1) << (i-1) for i in range(1, 4))


def final_hit(phase, word):
    """Use the shrinking cone after a contact. Only 9 more ticks are needed."""
    for i in range(12-phase):
        c = CLOCK >> (phase+i) & 1
        if not c and word & 1:
            return i
        word = (word*2+c) ^ (word | word >> 1)
    return None


def masks():
    """Compute phase sets by closure starting with the eight-bit header."""
    possible = {(i << 8) | 0x16 for i in range(32)}
    seen = [set() for _ in range(13)]
    phase = 11
    while possible:
        fresh = possible-seen[phase]
        seen[phase] |= fresh
        waiting = set()
        for word in fresh:
            if word % 8 != low(phase):
                raise AssertionError("phase mismatch")
            if phase in (2, 8) and not word & 8:
                if final_hit(phase, word) != 11-phase:
                    raise AssertionError("premature or missing hit")
            else:
                if not (CLOCK >> phase & 1) and word & 1:
                    raise AssertionError("untriggered contact")
                waiting.add(word)
        possible = successors(waiting, 13, phase)
        phase = (phase+1) % 13
    return tuple(sum(1 << (w >> 3) for w in group) for group in seen)


def seed(word):
    return Row(f"{word:016b}"[::-1], 1, WALL, "0")


def replay(row, horizon, *, backend="auto", flip=None):
    """Ordinary evolution unless flip specifies a diagnostic intervention."""
    windows = [(t, 0, 5) for t in range(horizon+1)]
    mode, out = sample(row, windows, backend=backend, flip=flip)
    contact = next((t for t, x in enumerate(out)
                    if t % 13 in (4, 10) and x[4] == "0"), None)
    hit = next((t for t, x in enumerate(out) if x[:2] == "01"), None)
    failure = next((t for t in range(13, len(out))
                    if out[t][0] != out[t-13][0]), None)
    return mode, contact, hit, failure


if __name__ == "__main__":
    print("checked states", sum(v.bit_count() for v in masks()))
    for word in SEEDS:
        print(hex(word), *replay(seed(word), 130))
        print(hex(word-256), *replay(seed(word-256), 130))
    # The runner records tick 30 before applying the diagnostic change.
    print("veto after sample", *replay(seed(SEEDS[0]), 130, flip=(30, 4)))
    for m in range(3):
        links = 7+13*m
        for bit in (0, 1):
            print("links", links, "bit", bit, *replay(install(links, bit), 1000+1677*m))
