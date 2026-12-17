"""Two literal pins, two generated-head dates and one stationary halt alarm."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, WALL
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

INPUTS = ("010", "011", "0010", "0001")
TABLE = ("10", "0")
MASKS = ((0x1816FC0, 0x10027C0), (0xAB5644, 0x830600))
SPAN = 1 << 14


def code(word):
    if word not in INPUTS:
        raise ValueError("unsupported request")
    return 0x7402469C | int(word[1]) << 16 | int(word[-1]) << 27


def source(word):
    """Return the cyclic tag trace up to and including the first empty or repeated state."""
    code(word)
    tape = word
    rows = []
    seen = set()
    while True:
        k = len(rows)
        rows.append((tape, age(k, tape)-age(0, word)))
        key = (k % 2, tape)
        if not tape or key in seen:
            return rows
        seen.add(key)
        tape = tape[1:] + (TABLE[k % 2] if tape[0] == "1" else "")


def diagnostic(word):
    rows = source(word)
    if rows[-1][0]:
        raise ValueError("no last head")
    rank = len(rows)-1
    t = rows[-2][1]
    z = code(word)
    pin = (walk(z, 1 << rank) ^ z).bit_length()
    if not pin or walk(z, t) >> (pin-1) & 1:
        raise AssertionError(("tap", word, pin))
    return t, t+pin


def replay(word, backend="auto", edit=False, full=False):
    """Check both moving masks over one complete period and the stationary receiver."""
    z = code(word)
    row = Row(f"{z:031b}"[::-1], 1, WALL)
    trace = source(word)
    positive = not trace[-1][0] and not edit
    flip = diagnostic(word) if edit else None
    samples = SPAN+(flip[0] if edit else 0) if full else 365
    name, raw = sample(row, ((t, t+1, 31) for t in range(samples)), backend, flip=flip)
    marks = [None, None]
    horizon = SPAN+(flip[0] if edit else 0)
    initial = z
    for t in range(horizon):
        if t < samples and z != int(raw[t][::-1], 2):
            raise AssertionError(("moving ray", word, t))
        if flip and t == flip[0]:
            # The native runner returns that tick before applying a diagnostic edit.
            z ^= 1 << (flip[1]-t-1)
            initial = z
        for j, (care, want) in enumerate(MASKS):
            if marks[j] is None and z & care == want:
                marks[j] = t
        z ^= z >> 1 | z >> 2
    if initial != z or marks != ([trace[-2][1], trace[-1][1]] if positive else [None, None]):
        raise AssertionError(("moving masks", word, edit, marks))
    _, raw = sample(row, ((t, 0, 17) for t in range(365)), backend, flip=flip)
    column = "".join(s[0] for s in raw)
    if positive:
        end = trace[-1][1]
        if column.index("000")+2 != end+228 or int(raw[end+227][::-1], 2) != 2*PACKET:
            raise AssertionError(("station", word))
        return name, marks, end+228
    if "000" in column or "01" in [s[:2] for s in raw] or int(raw[-1][1:12][::-1], 2) not in SAFE:
        raise AssertionError(("quiet", word, edit))
    return name, marks, None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="*", help="requests, defaults to all four")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true", help="compare full moving periods to ordinary rows")
    args = parser.parse_args()
    for word in args.words or INPUTS:
        print(word, source(word), replay(word, args.backend, full=args.full))
        if not source(word)[-1][0]:
            print("flip", diagnostic(word), replay(word, args.backend, edit=True, full=args.full))
