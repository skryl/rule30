"""Compare a list of bit fields on one Rule 30 orbit.

The installer reads the literal six-command tag tape once. It prepares
every digit position, including all positions after any possible mark.
The reference tag interpreter is used only to check the replay.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.digits.compass_bell_aperture_digits import PROGRAM
from research.compass_bell.xor.compass_bell_aperture_xor import Pair, encode as encode_pairs, replay as compare
from research.general.rule30.rule30 import binary


BLOCKS = {"0": "000000", "1": "000100", "/": "000010", ";": "000001"}
SYMBOL = {v: k for k, v in BLOCKS.items()}


def packet(xs):
    return "".join(BLOCKS[b] for u, v in xs for b in binary(u)+"/"+binary(v)+";")


def parse(word):
    """Accept precisely (data* separator data* terminator)*."""
    binary(word)
    fields = []
    left = None
    bits = []
    for i in range(0, len(word), 6):
        b = SYMBOL.get(word[i:i+6])
        if b in ("0", "1"):
            bits.append(b)
        elif b == "/" and left is None:
            left = "".join(bits)
            bits = []
        elif b == ";" and left is not None:
            fields.append((left, "".join(bits)))
            left = None
            bits = []
        else:
            raise ValueError(f"unexpected block at bit {i}")
    if left is not None or bits:
        raise ValueError("incomplete final record")
    return tuple(fields)


def schedule(word):
    """Compute digit planes from field weights with no equality test."""
    fields = parse(word)
    if not fields:
        return ()
    width = max(max(len(a), len(b)) for a, b in fields)
    counts = [(a.count("1"), b.count("1")) for a, b in fields]
    tests = [Pair(0, 0, len(word))]
    for d in range(max(1, width.bit_length())):
        for a, b in counts:
            m, n = a >> d, b >> d
            tests.append(Pair(m & 1, n & 1, 3*(m+n+2)))
    return tuple(tests)


def encode(word):
    """Install the complete finite patch between its two periodic tails."""
    return encode_pairs(schedule(word))


def decode(q):
    """Inspect the actual generated tape at a generation boundary."""
    records = []
    i = 0
    while i < len(q):
        fields = []
        for stop in ("010", "001"):
            start = i
            while q.startswith("100", i):
                i += 3
            if not q.startswith(stop, i):
                raise AssertionError(("unexpected queue", i, q))
            fields.append((i-start)//3)
            i += 3
        records.append(tuple(fields))
    return tuple(records)


def source(word):
    """Run every tag command to a marked head, exhaustion or exact cycle."""
    parse(word)
    q = word
    step = 0
    seen = set()
    generations = []
    while q and q not in seen:
        seen.add(q)
        if step:
            generations.append((step, decode(q)))
        for i, (phase, tape) in enumerate(PROGRAM.states(q, len(q))):
            if i == len(q):
                break
            if phase == 2 and tape.startswith("1"):
                return step+i, tuple(generations)
        if phase != 0 or i != len(q):
            raise AssertionError(("incomplete generation", q, i, phase))
        step += i
        q = tape
    return None, tuple(generations)


@dataclass(frozen=True)
class Experiment:
    backend: str
    mark: int | None
    first: int | None
    generations: tuple
    readings: tuple
    through: int


def replay(word, backend="auto", *, full=False):
    """Independently run the initialized row and the source interpreter."""
    pairs = schedule(word)
    result = compare(pairs, backend, full=full)
    mark, generations = source(word)
    if result.first != (None if mark is None else 100*mark+1):
        raise AssertionError(("first alarm", mark, result))
    # At each reached record end, correlate the actual source digits with
    # both physical sites and the output cell, including preceding misses.
    index = 1
    for j, records in generations:
        for m, n in records:
            j += 3*(m+n+2)
            if index == len(result.readings):
                if mark is not None or m or n:
                    raise AssertionError(("missing test", index, records))
                continue
            r = result.readings[index]
            if (r.a, r.b, r.test) != (m % 2, n % 2, 100*(j-1)):
                raise AssertionError(("misaligned operands", m, n, j, r))
            index += 1
            if mark == j-1:
                break
    return Experiment(result.backend, mark, result.first, generations,
                      result.readings, result.through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fields", nargs="*", help="pairs written as 101/10, /11, 1/ or /")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true", help="materialize the complete patch")
    args = parser.parse_args()
    try:
        raw = packet(pair.split("/") for pair in args.fields)
    except ValueError as exc:
        parser.error(str(exc))
    print("Raw tag tape", raw)
    trace = replay(raw, args.backend, full=args.full)
    for j, records in trace.generations:
        print("Step", j, "generated", *records)
    for event in trace.readings:
        print("Tick", event.meet, "sites -1 and 2", event.b, event.a,
              "tick", event.test, "XOR", event.output)
    print(trace.backend, "first marked step", trace.mark,
          "first 01", trace.first, "replayed through", trace.through)
