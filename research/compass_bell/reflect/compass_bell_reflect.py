"""A two-cell halt detector for arbitrary runs of 100 and 010, then 001."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.digits.compass_bell_aperture_digits import PROGRAM, TEXT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch.far.watch_far import commands, load, pack
from research.watch.program.watch_program import STABLE, WALL
from research.watch.store.watch_store import left_cone


def walk(bits):
    """Emit a literal tag tape with one signed step per interior block."""
    return "010000" + "".join(f"0{x}01{x}0" for x in binary(bits)) + "000001"


def extract(word):
    """Read the three data positions of each valid six-command block."""
    binary(word)
    if not word or len(word) % 6 or "1" in word[2::6] or word[5::6] != "0"*(len(word)//6-1)+"1":
        raise ValueError("expected (ab0cd0)*ab0cd1 with four free bits in each block")
    return "".join(letter for i in range(0, len(word), 6)
                   for offset, letter in ((1, "D"), (3, "U"), (4, "D"))
                   if word[i+offset] == "1")


def route(word):
    """Reverse traversal, one output per token plus the leading unit."""
    side = False
    out = []
    for x in reversed(extract(word)):
        out.append("1" if side else "0")
        side ^= x == "D"
    out.append("1" if side else "0")
    return "".join(reversed(out))


def lengths(word):
    """One track gets an extra mark per token. A D exchanges the tracks."""
    m, n = 0, 1
    for letter in extract(word):
        if letter == "D":
            m, n = n, m
        n += 1
    return m, n


def budget(width):
    size = width//2 + 1
    return width + size.bit_length() * (3*size)


def encode(word, *, compact=False):
    """Neither interpreter nor comparison is used to prepare the row."""
    m, n = lengths(word)
    slack = 0 if compact else budget(len(word))//30
    d, r = 2*(slack+m), 2*(slack+n)
    width = 155*(3*r+15)
    west = left_cone(commands(r, ""), width)[::-1].translate(TEXT).decode()
    east = f"{pack(d+2, load(6, 0, 0)):b}"[::-1]
    return Row(west+east, 1-width, WALL.translate(TEXT).decode(), "0")


def rank(letters):
    z = -1
    for x in letters:
        z = z-1 if x == "U" else -1-z
    return z


def source(word):
    """Run the actual tag queue through a first mark or an exact cycle."""
    extract(word)
    tokens = {"100": "U", "010": "D"}
    seen = set()
    waves = []
    q, step = word, 0
    while True:
        if step:
            if not q.endswith("001"):
                raise AssertionError(("missing terminator", q))
            letters = "".join(tokens[q[i:i+3]] for i in range(0, len(q)-3, 3))
            waves.append((step, letters))
            if q in seen:
                return None, tuple(waves)
            seen.add(q)
        for j, (phase, tape) in enumerate(PROGRAM.states(q, len(q))):
            if j == len(q):
                break
            if phase == 2 and tape.startswith("1"):
                return step+j, tuple(waves)
        if phase or j != len(q):
            raise AssertionError(("generation failed to return to phase zero", q))
        step += j
        q = tape


@dataclass(frozen=True)
class Trace:
    backend: str
    lengths: tuple
    waves: tuple
    mark: int | None
    first: int | None
    through: int


def replay(word, backend="auto", *, compact=False):
    row = encode(word, compact=compact)
    m, n = lengths(word)
    c = 0 if compact else budget(len(word))//30
    through = 60*(c+max(m, n))+150
    events = [(k, 0, 2) for k in range(through+1)] + [(through, 1, 13)]
    engine, values = sample(row, events, backend)
    first = next((i for i, s in enumerate(values[:-1]) if s == "01"), None)
    expected = None if m == n else 60*(c+min(m, n))+60+int(n < m)
    if first != expected:
        raise AssertionError(("bad alarm time", first, expected))

    if first is None and int(values[-1][::-1], 2) not in STABLE:
        raise AssertionError(("missing silent prefix", values[-1]))
    mark, waves = source(word)
    if (mark is None) != (first is None):
        raise AssertionError((mark, first))
    if mark is not None and (mark >= budget(len(word)) or (not compact and 2*mark > first)):
        raise AssertionError(("timing", mark, first))
    return Trace(engine, (m, n), waves, mark, first, through)


def packets(bits, backend="auto", *, literal=False, direct=False):
    """Use a packet per ordered pair, or two consecutive packets per sign."""
    if direct:
        from research.hidden_tile.difference.hidden_tile_difference import replay as test_packets
    else:
        from research.hidden_tile.balance.hidden_tile_balance import replay as test_packets

    word = bits if literal else walk(bits)
    signs = route(word) if literal else bits
    if direct:
        engine, result = test_packets(signs, backend=backend)
    else:
        engine, result = test_packets(signs, backend=backend, unequal=True)
    mark, _ = source(word)
    if (mark is None) != (not result.hits):
        raise AssertionError((word, mark, result))
    return engine, mark, result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="walk steps, 1 for +1 and 0 for -1")
    parser.add_argument("--literal", action="store_true", help="use the raw tag tape instead")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--packets", action="store_true", help="use the quadratic packet encoder")
    mode.add_argument("--direct", action="store_true", help="use a pair of adjacent blocks per sign")
    mode.add_argument("--compact", action="store_true", help="drop common time padding")
    parser.add_argument("--backend", choices=("auto", "python", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if args.packets or args.direct:
        engine, mark, result = packets(args.bits, args.backend, literal=args.literal, direct=args.direct)
        print("mark", mark)
        print(engine, result)
        return
    tape = args.bits if args.literal else walk(args.bits)
    trace = replay(tape, args.backend, compact=args.compact)
    print("tag input", tape)
    for j, letters in trace.waves:
        print(f"step {j:5}, rank {rank(letters):+4}    {letters}E")
    print("mark", trace.mark, "lengths", trace.lengths)
    print(trace.backend, "first 01", trace.first, "checked through", trace.through)


if __name__ == "__main__":
    main()
