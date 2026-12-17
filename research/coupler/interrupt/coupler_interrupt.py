"""Small disturbances one full Climb cycle before a later header."""
from argparse import ArgumentParser

from research.canal.climb.canal_climb import cycle, medium, mount
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.coupler.climb.coupler_climb import compress, stage, successor
from research.coupler.causal.coupler_projection import advance

HEADER = next(cycle())[0][2]
WIDTHS = (216, 217, 218, 215, 210, 206, 195, 188, 180, 174,
          159, 154, 150, 145, 140, 133, 121)


def pull(word, width, pair):
    """Reconstruct the earlier interval from its two free eastern bits."""
    for i in range(width-1, -1, -1):
        pair = (pair << 1) | ((word >> i ^ bool(pair & 3)) & 1)
    return pair


def ancestors():
    """All possible prefixes after truncating at the given widths."""
    width = WIDTHS[0]
    words = {medium(123, 16) | HEADER << 123}
    yield width, words
    for size in WIDTHS[1:]:
        mask = (1 << size)-1
        words = {(pull(value, width, pair) >> 1) & mask
                 for value in words for pair in range(4)}
        width = size
        yield width, words


def emit():
    print("def layer : Nat → Band")
    all_rows = list(ancestors())
    for i, (width, words) in enumerate(all_rows):
        hints = []
        if i<16:
            m, next_words = all_rows[i+1]
            for word in sorted(words):
                packed = 0
                for pair in range(4):
                    y = pull(word, width, pair)
                    j = sorted(next_words).index((y>>1) % (1<<m))
                    hint = j + ((y & 1) << 8) + ((y >> (m+1)) << 9)
                    assert hint < 1<<32
                    packed |= hint << (32*pair)
                hints.append(packed)
        key = str(i) if i < 16 else "_"
        print(f"  | {key} => ⟨{width},[" +
              ",\n      ".join(hex(w) for w in sorted(words)) + "],\n     [" +
              ",\n      ".join(hex(q) for q in hints) + "]⟩")


def flight(bit):
    """Project the common two-tick arrival and both-sided updates thereafter."""
    width, words = list(ancestors())[-1]
    words = {w ^ 1 << (bit-1) for w in words}
    for t in range(2):
        words = advance(words, t, width)
    end = 336 if bit == 106 else 61
    for t in range(2, end+1):
        width, words = compress(width, words)
        yield width, words
        if t < end:
            width, words = successor(t, (width, words))
            if not words:
                raise AssertionError("empty projection")


def emit_flight():
    for bit, name in ((106, "send"), (95, "shut")):
        initial, *path = list(flight(bit))
        print(f"def {name}Start : Stage := " + stage(initial))
        print(f"def {name}Path : List Stage :=\n  [" +
              ",\n   ".join(map(stage, path)) + "]\n")


def replay(n, k, east, bit, backend="auto"):
    """Edit an initial bit for k=0, or make a diagnostic copy at tick 16k."""
    if not 0 <= k < n or bit not in (95, 105, 106):
        raise ValueError("expected an unfinished cycle and site 95, 105 or 106")
    if bit == 105 and k+2 > n:
        raise ValueError("site 105 requires two remaining cycles")
    b = 123*k
    target = 403*k + (323 if bit == 105 else 336)
    row = mount(n, east)
    flip = (16*k, b+bit)
    if k == 0:
        data = list(row.data)
        i = bit - row.start
        data[i] = str(1-int(data[i]))
        row = Row("".join(data), row.start, row.left, row.right)
        flip = None
    queries = [(t, 0, 2) for t in range(target+81)] + [(target, 1, 16)]
    mode, result = sample(row, sorted(queries), backend, flip=flip)
    table = dict(zip(sorted(queries), result))
    first = next((t for t in range(target+81) if table[t, 0, 2] == "01"), None)
    packet = int(table[target, 1, 16][::-1], 2)
    if bit in (105, 106):
        if first != target or packet != 0xADB:
            raise AssertionError("unexpected return")
    elif first is not None:
        raise AssertionError("unexpected report")
    return mode, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true")
    parser.add_argument("--flight", action="store_true")
    args = parser.parse_args()
    if args.flight:
        emit_flight()
    elif args.table:
        emit()
    else:
        for size, words in ancestors():
            print(size, len(words))
        print(*(hex(k >> 93) for k in sorted(words)))
