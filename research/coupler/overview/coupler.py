"""Replay a Canal sender whose easternmost bit selects send on zero."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE


PHASE = 4
STOCK = 0x1810D0C7
WALL = "".join(str(x >> PHASE & 1) for x in COLUMNS)


def install(links, contact, tail="0"):
    if links < 0 or contact not in (0, 1):
        raise ValueError("expected nonnegative links and a bit")
    word = STOCK | (contact << 30)
    return Row(f"{word:031b}"[::-1], 41*links+1, WALL, tail)


def successors(words, width, phase):
    """Admit a fresh arbitrary bit above the window at each step."""
    top = 1 << width
    c = CLOCK >> (phase % 13) & 1
    return {((2*x+c) ^ (x | x >> 1)) % top
            for w in words for x in (w, w+top)}


def stages(contact):
    """Regenerate the two finite certificates in Rule30/CouplerPlate.lean."""
    width, words = 31, {STOCK | (contact << 30)}
    end = 42 if contact else 72
    for t in range(end+1):
        size = width-6
        fixed = min(words) % (1 << size)
        free = tuple(x >> size for x in sorted(words))
        if any(x % (1 << size) != fixed for x in words):
            raise AssertionError("lost common prefix")
        yield size, fixed, free
        if t == end:
            break
        p = (PHASE+t) % 13
        if not (CLOCK >> p & 1) and any(x & 1 for x in words):
            raise AssertionError("early 01")
        words = successors(words, width, p)
        delta = 0
        first = min(words)
        for w in words:
            delta |= w ^ first
        if delta:
            shared = (delta & -delta).bit_length()-1
            width = min(width, shared+6)
            words = {w % (1 << width) for w in words}
    if contact:
        quiet = SAFE
        for p in range((PHASE+end) % 13):
            quiet = successors(quiet, 11, p)
        if width < 11 or any(w % 2048 not in quiet for w in words):
            raise AssertionError("lock")
    elif width < 16 or any(w % 65536 != PACKET for w in words):
        raise AssertionError("packet")


def replay(links, contact, tail="0", backend="auto"):
    """Sample ordinary evolution on a finite cone at the origin."""
    row = install(links, contact, tail)
    expected = 72+129*links
    queries = [(t, 0, 17) for t in range(expected+15)]
    mode, out = sample(row, queries, backend=backend)
    alarm = next((t for t, x in enumerate(out) if x[:2] == "01"), None)
    miss = next((t for t in range(13, len(out)) if out[t][0] != out[t-13][0]), None)
    if contact:
        if (alarm, miss) != (None, None):
            raise AssertionError((alarm, miss))
    else:
        if (alarm, miss) != (expected, expected+1):
            raise AssertionError((alarm, miss))
        if int(out[alarm][1:][::-1], 2) != PACKET:
            raise AssertionError("packet")
        if out[miss-13][0]+out[miss][0] != "10":
            raise AssertionError("missed high")
    return mode, alarm, miss


if __name__ == "__main__":
    for bit in (0, 1):
        path = tuple(stages(bit))
        print("contact", bit, "verified steps", len(path)-1)
        for n in range(4):
            print("links", n, *replay(n, bit))
