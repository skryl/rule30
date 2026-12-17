"""Tighter necessary prefix when the next two Climb cycles are intact."""
from argparse import ArgumentParser

from research.canal.climb.canal_climb import medium
from research.coupler.climb.coupler_climb import compress, stage, successor
from research.coupler.causal.coupler_projection import advance
from research.coupler.interrupt.coupler_interrupt import HEADER, pull

WIDTHS = (339, 329, 316, 310, 305, 301, 297, 289, 288, 287, 287,
          283, 273, 269, 265, 264, 257, 249, 248, 245, 241, 238,
          231, 223, 214, 206, 194, 188, 181, 178, 156, 134, 112)


def ancestors():
    words = {medium(246, 32) | HEADER << 246}
    for t, width in enumerate(WIDTHS):
        if t:
            words = {(pull(w, WIDTHS[t-1], z) >> 1) % (1 << width)
                     for w in words for z in range(4)}
        yield width, sorted(words)


def emit():
    print("def catalog : Nat → Band")
    rows = list(ancestors())
    for i, (width, words) in enumerate(rows):
        hints, changes = [], 0
        for w in words:
            changes |= words[0] ^ w
            if i == 32:
                continue
            m, successors = rows[i+1]
            packed = 0
            for pair in range(4):
                y = pull(w, width, pair)
                j = successors.index((y >> 1) % (1 << m))
                hint = j + ((y & 1) << 8) + ((y >> (m+1)) << 9)
                assert j < 256 and hint < (1 << 32)
                packed |= hint << (32*pair)
            hints.append(packed)
        fixed = (changes & -changes).bit_length()-1 if changes else width
        base = words[0] % (1 << fixed)
        key = str(i) if i < 32 else "_"
        print(f"  | {key} => group {width} {fixed} {base:#x}")
        print("    [" + ",\n     ".join(hex(w >> fixed) for w in words) + "]")
        print("    [" + ",\n     ".join(map(hex, hints)) + "]")


def rising_words():
    """Recover a stronger 123-site projection before the final truncation."""
    width, words = list(ancestors())[-2]
    return {(pull(w, width, z) >> 1) % (1 << 123) for w in words for z in range(4)}


def rising():
    width = 123
    words = {x ^ 1 << 104 for x in rising_words()}
    for t in range(2):
        words = advance(words, t, width)
    for t in range(2, 324):
        width, words = compress(width, words)
        yield width, words
        if t < 323:
            width, words = successor(t, (width, words))


def emit_rising():
    first, *path = list(rising())
    print("def raisedStart : Stage := " + stage(first))
    print("def raisedPath : List Stage :=\n  [" +
          ",\n   ".join(map(stage, path)) + "]\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rise", action="store_true")
    if parser.parse_args().rise:
        emit_rising()
    else:
        emit()
