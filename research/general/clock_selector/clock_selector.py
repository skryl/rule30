"""Build literal Rule 30 inputs for a timing comparison and a fixed detector.

Increasing bit numbers follow increasing ordinary sites. The finite slice
retains the exact past light cones of the requested fixed observations.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from research.forward.overview.forward_gate import PACKETS, command
from research.forward_loom.weave.forward_loom_weave import BLOCK, COMMAND, PAD, field, pair, step

PACKET = tuple(int(s[::-1], 2) for s in PACKETS)
CLOCK = int((Path(__file__).parent.parent / "clock_passage" / "paths.txt")
            .read_text().splitlines()[-1].split()[3], 16) >> 1
MARK = 0b00101010  # left to right, 01010100
MASK = (1 << 392) - 1


def periodic(seed, width, drive):
    """One right-driven period, recorded before each tick."""
    mask = (1 << width) - 1
    x = seed
    result = []
    for upper in drive:
        result.append(x)
        x = step(x | (upper << width)) & mask
    assert x == seed
    return tuple(result)


RECEIVER = periodic(CLOCK, 392, map(pair, range(68)))


def sky_ports():
    x = PACKET[2]
    result = []
    for _ in range(12):
        result.append(x & 3)
        x = step(x | (x << 456)) % (1 << 456)
    assert x == PACKET[2]
    return tuple(result)


PORTS = sky_ports()


def checker(phase):
    return (1, 2) if phase % 2 else (2, 1)


def measure(w, bit):
    """Independent reference semantics, never called by the encoder."""
    score = 0
    for a in w:
        if a == "-":
            bit ^= 1
        else:
            score += int(a) == bit
    return score, bit


def layout(w, k):
    if set(w) - COMMAND.keys() or not isinstance(k, int) or k < 0:
        raise ValueError("expected a word over 0,1,- and a nonnegative lower bound")
    base = sum(954 if c == "-" else 2969 for c in w)
    idx = (2677 + base + 34*k + 313) % 12
    e = idx % 3
    m = (-(idx+2*e)//3) % 4
    date = 1697 + base + 998*e + 1095*m + 980 + 34*k
    blocks = "".join(COMMAND[a] for a in w) + "E" * (1+e) + "M"*m + "N"
    return blocks, date


def pulse(blocks, bit, high=0):
    if bit not in (0, 1) or high < 0:
        raise ValueError("expected a bit and a nonnegative suffix")
    x = PAD | (bit << 957) | (high << 958)
    width, phase = 0, 17
    for b in blocks:
        n, delta, _ = BLOCK[b]
        x = (x << n) | field(b, phase % 34)
        width += n
        phase += delta
    return x, width, phase


def switch(w, bit, stored, target, high=0):
    """The register version, including two lower sites for a subsequent gate."""
    blocks = "".join(COMMAND[a] for a in w)
    x, _, phase = pulse(blocks, bit, high)
    clock = RECEIVER[(phase + 34*(1-stored)) % 68]
    return (x << 396) | (clock << 4) | ((phase & 1) << 3) | ((target ^ (phase>>1 & 1)) << 2)


def pull_byte(key):
    """Solve eight triangular equations from high to low."""
    w = key & 0x300
    for i in reversed(range(8)):
        w |= (((key >> i) & 1) ^ bool((w >> (i+1)) & 3)) << i
    return w & 255


PULL = bytes(map(pull_byte, range(1024)))


def rewind(word, width, drive, ticks):
    """Recover the lower initial word for a known periodic pair above it.

    Output bits at low rays depend only on higher rays. Extra low padding
    allows byte steps without changing any retained predecessor bit.
    """
    n = (width+7)//8
    pad = 8*n-width
    row = bytearray((word << pad).to_bytes(n, "big"))
    table = PULL
    period = len(drive)
    for t in reversed(range(ticks)):
        carry = drive[t % period] << 8
        for i, byte in enumerate(row):
            updated = table[carry | byte]
            row[i] = updated
            carry = (updated & 3) << 8
    return int.from_bytes(row, "big") >> pad


@lru_cache(maxsize=8)
def gate_tape(date, phase, gates):
    """Independent of the input bit, including all inverse steps."""
    n = date + 313 + 312*len(gates)
    assert n % 12 == 0
    count = n//12+1
    tape = 0
    for op in gates + (2,)*count:
        tape = (tape << 456) | PACKET[op]
    width = 456*(len(gates) + count)
    word = rewind(tape, width, checker(1), 7)
    word = rewind((21 << width) | word, width+6, checker(phase), date+306)
    return word, width, n + 312*count


@lru_cache(maxsize=8)
def wall(ticks, size):
    """Only the part of the lower half-line visible in the requested cone."""
    alternating = sum(1 << i for i in range(size % 2, size, 2))
    return rewind(alternating, size, PORTS, ticks)


@dataclass(frozen=True)
class Instance:
    word: int
    left: int
    pin: int
    handoff: int
    deadline: int
    span: int
    gates: int


def encode(w, k, bit, gates=(), after=0):
    """Use only the script, threshold, input and finite gate list.

    The same physical row is obtained on all common sites when after grows.
    """
    if after < 0:
        raise ValueError("the extra number of rows must be nonnegative")
    blocks, date = layout(w, k)
    pulse_word, width, phase = pulse(blocks, bit)
    stored = (phase+date) % 68 >= 34
    clock = RECEIVER[(phase + 34*(1-stored)) % 68]
    ops = tuple(command(f, a) for f, a in gates)
    tape, span, deadline = gate_tape(date, phase, ops)
    west = wall(deadline, 7+after)
    word = (((pulse_word << 392 | clock) << (span+6) | tape) << (7+after)) | west
    left = -deadline-7-after
    pin = span+398+width+957-deadline
    return Instance(word, left, pin, date+313, deadline, span, len(gates))


def replay(row, edit=None):
    """Observe ordinary sites −7 through 0 every tick. No score or gate lookup.

    The optional diagnostic flips the generated operand after edit gates.
    No intervention occurs on a normal run.
    """
    if edit is not None and edit not in range(row.gates+1):
        raise ValueError("invalid intervention point")
    x = row.word
    hits, tokens = [], []
    last = -row.left-7
    for t in range(last+1):
        i = (t-row.handoff)//312
        if 0 <= i <= row.gates and t == row.handoff+312*i:
            ray = row.span-456*i + last-row.deadline+7
            if i == edit:
                x ^= 1 << ray
            tokens.append((x >> ray) & 15)
        if ((x >> (last-t)) & 255) == MARK:
            hits.append(t)
        x = step(x)
    return tuple(tokens), tuple(hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--lower", type=int, default=0)
    parser.add_argument("--after", type=int, default=0)
    args = parser.parse_args()
    for bit in (0, 1):
        row = encode(args.word, args.lower, bit, after=args.after)
        tokens, hits = replay(row)
        print("input", bit, "pin", row.pin, "handoff", row.handoff, "tokens", tokens,
              "deadline", row.deadline, "hits", hits)
