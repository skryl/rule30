"""Can a proposed Canal sender occur after a given number of quiet ticks?"""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, tick


def clock(phase):
    return CLOCK >> (phase % 13) & 1


def parents(phase, width, word):
    """All possible width+1 eastern prefixes one quiet tick earlier.

    The phase belongs to the output row. Start with sites width, width+1
    of the preceding row and solve each local equation from east to west.
    """
    c = clock(phase - 1)
    for prefix in range(4):
        for i in reversed(range(width)):
            left = (word >> i & 1) ^ bool(prefix & 3)
            prefix = 2 * prefix + left
        if prefix & 1 == c and (c or not prefix & 2):
            yield prefix >> 1


def origins(phase, width, word, wait):
    """Every initial eastern prefix of length width+wait, with no cap.

    The set can grow exponentially. Keep the requested wait small.
    """
    if width < 0 or wait < 0 or not 0 <= word < 1 << width:
        raise ValueError("invalid width, wait or word")
    choices = {word}
    for j in range(wait):
        choices = {y for x in choices for y in parents(phase-j, width+j, x)}
        if not choices:
            break
    return choices


def levels():
    """Depth certificate by forward propagation, forgetting the sixth bit."""
    rows = [set(range(32)) for _ in range(13)]
    last = [[0] * 32 for _ in rows]
    for depth in range(17):
        following = [set() for _ in rows]
        for p, options in enumerate(rows):
            for word in options:
                last[p][word] = depth
                if clock(p) or word % 2 == 0:
                    for extra in (0, 32):
                        following[(p+1) % 13].add(tick(word + extra, clock(p)) % 32)
        rows = following
    return last


def certificate():
    for p, row in enumerate(levels()):
        bits = sum(v << (5*i) for i, v in enumerate(row))
        yield f"  | {p} => 0x{bits:040x}"


def replay(phase, width, word, wait, seed, tail="0", backend="auto"):
    """Check an unedited orbit, including the whole waiting interval."""
    start = (phase - wait) % 13
    west = "".join(str(c >> start & 1) for c in COLUMNS)
    initial = Row(f"{seed:0{width+wait}b}"[::-1][:width+wait], 1, west, tail)
    checks = [(t, 0, 2) for t in range(wait)] + [(wait, 0, 1+width)]
    name, frames = sample(initial, checks, backend)
    for t, pair in enumerate(frames[:-1]):
        if pair == "01" or pair[0] != str(clock(start+t)):
            raise AssertionError((seed, t, pair))
    if frames[-1] != str(clock(phase)) + f"{word:0{width}b}"[::-1][:width]:
        raise AssertionError((seed, wait, frames[-1]))
    return name


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", action="store_true")
    args = parser.parse_args()
    if args.certificate:
        print(*certificate(), sep="\n")
    else:
        for p, n, v, t in ((4, 31, 0x1810d0c7, 2), (4, 31, 0x5810d0c7, 2),
                           (4, 17, 0xd0c7, 3), (6, 7, 0x3c, 1),
                           (12, 10, 0x133, 1), (0, 1, 1, 15), (0, 1, 1, 16)):
            choices = origins(p, n, v, t)
            checked = {replay(p, n, v, t, z) for z in choices}
            print(p, n, hex(v), t, len(choices), sorted(checked))
