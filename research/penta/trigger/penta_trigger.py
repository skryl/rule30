"""One input bit, repeated generated choices and two independent Penta jobs.

The direct replay uses the binary cyclic tag semantics. The graph
replay applies exactly the same words with structural sharing.
"""
from argparse import ArgumentParser

from research.penta.overview.penta_compiler import Machine, SLOT, compile_two
from research.penta.counter.penta_counter import encode

LEFT = "0001301"
RIGHT = "3330010030011013113"
SAMPLE = (("halt",), ("incX", 1))


def key(p, q, digits):
    parts = []
    for d in map(int, digits):
        parts.append("3" * ((d - p) % 5) + "0")
        p = d
    return "".join(parts) + "3" * ((q - p) % 5)


def bits(digits):
    return "".join("0" * d + "1" + "0" * (4 - d) for d in map(int, digits))


def pack(u, v, k, q):
    if k < 0 or q not in (0, 1) or set(u + v) - set("01234"):
        raise ValueError("need digits 0..4, a nonnegative depth and one bit")
    sel = "".join(SLOT[i][int(d)] for i, word in enumerate((u, v)) for d in word)
    block = key(1, 0, LEFT + sel + RIGHT)
    for j in range(k):
        block = key(0, int(j == 0), block)
    return ("10000" if q else "00000") + bits(block) + ("0" if k == 0 else "")


def direct(payload, u, v, k, q, edit=None):
    """Optional diagnostic head edit at generated choice 1..k+1."""
    if set(payload) - set("01234") or edit is not None and not 1 <= edit <= k + 1:
        raise ValueError("invalid payload or edit outside the generated choices")
    rules = ("10000", "10", "10000", "0", bits(payload))
    word = pack(u, v, k, q)
    offset = 0
    observed = []
    for sweep in range(k + 5):
        if sweep <= k + 1:
            if edit == sweep:
                word = str(1 - int(word[0])) + word[1:]
            observed.append((offset, int(word[0])))
        size = len(word)
        word = "".join(rules[(offset + i) % 5] for i, b in enumerate(word) if b == "1")
        offset += size
    positions = "".join(str((offset + i) % 5) for i, b in enumerate(word) if b == "1")
    return observed, (offset + len(word)) % 5, positions


def jobs(k, q, edit=None):
    """The low job halts, the high job increments X in a loop."""
    if k < 0 or q not in (0, 1) or edit is not None and not 1 <= edit <= k + 1:
        raise ValueError("invalid depth, selector or edit")
    g = compile_two(SAMPLE)
    f = Machine(g, g.program)
    targets = [g.tape(encode(pc, 0, 0)) for pc in (0, 1)]
    word = g.join([g.leaf(LEFT), g.choose(*targets), g.leaf(RIGHT)])
    word = g.key(1, 0, word)
    for j in range(k):
        word = g.key(0, int(j == 0), word)
    end = 5 * (1 + g.length[word]) + (k == 0)
    initial = end
    word = g.pair(q, word)
    dates = []
    start = 0
    for sweep in range(k + 5):
        if sweep <= k + 1:
            if edit == sweep:
                word = (g.split(word, 1)[1] if q else g.pair(start % 5 + 1, word))
            dates.append((start, int(g.digit(word, 0) == start % 5)))
        new_end = end + f.cost(word)
        _, word = f.sweep(end % 5, word)
        start, end = end, new_end
    if end % 5 or not g.equal(word, targets[dates[-1][1]]):
        raise AssertionError("selected job does not match the full output word")
    for _ in range(g.period):
        end, (_, word) = end + f.cost(word), f.sweep(end % 5, word)
    return initial, dates, g.length[word]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--edit", type=int)
    options = parser.parse_args()
    for control in (0, 1):
        length, reads, remaining = jobs(options.depth, control, options.edit)
        print("initial bit", control, "binary length", length)
        print("command and bit", *reads)
        print("highs after one instruction", remaining)
