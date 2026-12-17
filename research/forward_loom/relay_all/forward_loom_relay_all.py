"""Slot-one reachability for every binary tape on the 1,1,01 program."""
from argparse import ArgumentParser

from research.compass_queue.flare_relay import compass_queue_flare_relay as relay
from research.forward_loom.feed import forward_loom_feed as feed
from research.forward_loom.switch.forward_loom_switch import build
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


ID = (0, 1, 2)
HIT = (0, 0, 0)
SEED = (2, 1, 1)
INSPECT = ((0, 2, 0), HIT, (0, 0, 1))
CHECK = ((0, 2, 0), (0, 0, 2))


def level(word):
    return max(0, (len(word)-1)//3-1)


def complement(w):
    return w[:-1]+str(1-int(w[-1])) if w else ""


def mate(word):
    if not binary(word).startswith("1"):
        raise ValueError("mate requires a word beginning with one")
    return "0"+(complement(word[1:]) if len(word)%3 == 1 else word[1:])


def commands(word):
    """One operation block per input position plus a final test."""
    if not binary(word):
        return [ID]
    w = word[1:]
    q = len(word)%3
    if q == 1 and word[0] == "1":
        w = complement(w)
    rest = [INSPECT[i%3] if x == "1" else ID for i, x in enumerate(w, 1)]
    if q < 2:
        return [ID if q else SEED]+rest+[CHECK[q]]
    # At slot two only the first one in the suffix needs a special map.
    j = w.find("1")
    if j < 0:
        return [ID]*(len(word)+1)
    p = (j+1)%3
    rest[j] = (SEED, HIT, ID)[p]
    return [ID]+rest+[CHECK[int(p == 0)]]


def encode(word, *, through=None):
    return feed.encode(build(commands(word)), level(word), word.startswith("1"), through=through)


def reference(word):
    """Independent source run. Stop only on a mark, explicit cycle or empty tape."""
    seen = set()
    for p, w in relay.PROGRAM.states(word, 8*len(word)+10):
        if p == 1 and w.startswith("1"):
            return True
        if not w or (p, w) in seen:
            return False
        seen.add((p, w))
    raise AssertionError(("source failed to settle", word))


def projection(m, b, *, backend="auto"):
    """Check the passive prefix reader on the exact original-family patch."""
    word = relay.tape(m, b)
    ops = build(commands(word))
    _, _, shift, _ = feed.geometry(m, len(ops))
    row = feed.encode(ops, m, b, register_only=True)
    t = 3*(m+1)
    windows = [(i, 8+shift, 44+104*t) for i in range(t+1)]
    _, strips = sample(row, windows, backend)
    for i, strip in enumerate(strips):
        # Recreate the 143-site plate, including cell 8.
        view = strip[1:143]+strip
        if relay.read_prefix(view) != (m, b, i):
            raise AssertionError(("projection", i))
    return len(strips)


def replay(word, *, edit=False, full=True, backend="auto"):
    ops = build(commands(word))
    result = feed.replay(ops, level(word), word.startswith("1"), edit=edit,
                         full=full, backend=backend)
    if (result[1][-1] == 0) != reference(mate(word) if edit else word):
        raise AssertionError(("source", word, edit))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1010")
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--register-only", action="store_true")
    args = parser.parse_args()
    print(replay(args.word, edit=args.edit, backend=args.backend, full=not args.register_only))
