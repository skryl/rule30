"""A single selector rewrites a whole binary register in 52 source sweeps."""
from argparse import ArgumentParser
from functools import cache

from .bobbin_logic_return_index import binary_encoder
from .bobbin_logic_return_program import Compiler
from .bobbin_logic_return_subst import block
from .bobbin_logic_return_tail_mirror_select import run
from .bobbin_logic_return_tail_resonance_launch import delay, encode

LEAD = encode("141234011122")
TRIGGER = encode("2021123231110041122422003432000100") + "3333"
CURSOR = ("3", "2")
LANE = ("44300232", "40043000132")
FINISH = ("44444444444444144444444444144444444444444140",
          "444444444444441444444444444410" + "0"*11)
IMAGES = (("4024", "40"), ("240", "2"))


def payload(w):
    if set(w) - set("01"):
        raise ValueError("expected binary data")
    return w.translate(str.maketrans("01", "21"))


def update(bit, w):
    delay(bit)
    payload(w)
    return "".join("0" if d == "1" else ("01" if bit else "001") for d in w)


def decode(zeros, ones):
    """Recover the directives, earliest first, for the initial word 001."""
    bits = []
    while (zeros, ones) != (2, 1):
        if not 0 < ones < zeros:
            raise ValueError("counts are outside the directive code")
        q, r = divmod(zeros, ones)
        if q not in (1, 2):
            raise ValueError("invalid partial quotient")
        bits.append(str(2-q))
        zeros, ones = ones, r
    return "".join(reversed(bits))


def command(c, arm, bit):
    """Apply the given exit route to an entire continuation, then pack it."""
    path = FINISH[bit]
    root = c.convert(CURSOR[bit]+path[:-1], path, c.text(arm))
    emit = tuple(c.text(block(("", d) if bit else (d, ""))) for d in "01234")

    @cache
    def pack(node):
        value = c.pool.nodes[node]
        if isinstance(value, tuple):
            return c.pool.pair(pack(value[0]), pack(value[1]))
        return c.pool.join(*(emit[int(d)] for d in value))

    return pack(root)


def install(arms, w, bit):
    """A DAG of the literal input. The same DAG nodes represent repeated words."""
    delay(bit)
    payload(w)
    if len(arms) != 2 or any(set(s) - set("01234") for s in arms):
        raise ValueError("expected two words over the five phases")
    c = Compiler()
    bank = c.pool.pair(*(command(c, arm, b) for b, arm in enumerate(arms)))
    body = c.pool.join(bank, c.text(LEAD), c.text(payload(w)))
    raw, _, fill = binary_encoder(c.pool)
    left = raw.join(fill(body), raw.literal("000"))
    root = raw.chain((left, raw.literal(str(int(bit))+"0"),
                      fill(c.text(TRIGGER)), raw.literal("0000")))
    return raw, root, raw.length[left]


def replay(arms, w, bit):
    """Run all 52 sweeps of the binary source without branch-specific steering."""
    raw, root, _ = install(arms, w, bit)
    return run(raw, root, 52)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data")
    parser.add_argument("zero")
    parser.add_argument("one")
    args = parser.parse_args()
    arms = args.zero, args.one
    for b in range(2):
        r = replay(arms, args.data, b)
        expected = arms[b] + payload(update(b, args.data))
        if r.state != (0, tuple(map(int, expected))):
            raise AssertionError("source and substitution disagree")
        print(f"Selector {b} sends {args.data} to {update(b, args.data)}. "
              f"The input has {r.bits:,} bits and uses {r.commands:,} commands.")


if __name__ == "__main__":
    main()
