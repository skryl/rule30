"""A hidden tape with a two-input start gate, growing register and fixed alarm."""
import argparse
from dataclasses import dataclass
from itertools import product

from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.overview.hidden_tile import WORDS

MARK = 51
A = (128, 129)
B = (135, 138, 139)


def install(a, b, word):
    """Use both input flags independently. No product is encoded."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("two binary inputs required")
    header = list(WORDS[0]*6)
    for sites, value in ((A, a), (B, b)):
        if value:
            for i in sites:
                header[i] = str(1-int(header[i]))
    body = "".join(WORDS[0]+2*WORDS[int(c)] for c in reversed(binary(word)))
    return Row(body+"".join(header), -68*len(word), WORDS[0][::-1], WORDS[0])


def cone(row, left, right):
    """Return bits at all initial coordinates from left through right."""
    if left > row.start or right < row.start+len(row.data)-1:
        raise ValueError("window must include the whole installation")
    low = row.start-left
    high = right+1-row.start-len(row.data)
    l = (row.left * ((low+25)//26))[:low]
    r = (row.right * ((high+25)//26))[:high]
    return int(r[::-1]+row.data[::-1]+l, 2)


def update(bits):
    return bits ^ ((bits >> 1) | (bits >> 2))


@dataclass(frozen=True)
class Run:
    intermediate: int
    xor: int
    carry: int
    transfers: tuple
    first: int | None


def replay(a, b, word="", *, flip=False, wait=0, extra=0):
    """Measure every detector tick. A flip is an optional comparison at
    tick 2+170*wait. The underlying orbit receives no other intervention.
    """
    row = install(a, b, word)
    if min(extra, wait) < 0 or (wait and (a or not flip)):
        raise ValueError("a late flip needs a sleeping tape with A=0")
    start = 170*wait
    m = len(word)+17*wait
    origin = 10*m
    limit = start+917+68*m+extra
    left, right = -limit, origin+156+limit
    x = cone(row, left, right)
    first = intermediate = xor = carry = None
    transfers = [[None, None] for _ in word]
    for tick in range(limit+1):
        t = tick-start
        if t == 2:
            k = origin+131-left
            intermediate = (x >> k) & 1
            if flip:
                x ^= 1 << k
        if first is None and (x >> (2-left)) & 127 == MARK:
            first = tick
        if t == 9:
            xor = (x >> (origin+138-left)) & 1
        if t == 13:
            carry = (x >> (origin+138-left)) & 1
        index, phase = divmod(t-119, 68)
        if 0 <= index < len(word) and phase in (24, 34):
            j = origin+119-10*index
            second = int(phase == 34)
            transfers[index][second] = (x >> (j+6-3*second-left)) & 1
        x = update(x)
        left += 1
    return Run(intermediate, xor, carry, tuple(map(tuple, transfers)), first)


def register(a, b, word, width):
    """Find the rightmost nonreturn at delays 68,136,… then sample the
    corresponding digits on a second replay, every 68 ticks.
    """
    if not 1 <= width <= 9:
        raise ValueError("the short replay accepts widths 1 through 9")
    row = install(a, b, word)
    target = 68*(1 << width)
    left = min(row.start, 10*len(word)-2*target)
    end = 10*len(word)+139
    initial = cone(row, left, end+2*target+26)
    mask = (1 << (end-left+1))-1
    times = {68 << i for i in range(width)}
    sites = []
    x = initial
    for t in range(1, target//2+1):
        x = update(x)
        if t in times:
            delta = (x ^ initial) & mask
            if delta:
                sites.append(left+delta.bit_length()-1)
    x = initial
    values = []
    for t in range(target):
        if t % 68 == 0:
            values.append("".join(str((x >> (site-left)) & 1) for site in sites))
        x = update(x)
    return sites, values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="10110")
    parser.add_argument("--flip", action="store_true",
                        help="flip the one generated control in a comparison run")
    parser.add_argument("--wait", type=int, default=0, help="wait for 170-tick cycles before the flip")
    parser.add_argument("--digits", type=int, help="show the active register on a second ordinary replay")
    args = parser.parse_args()
    if args.wait < 0 or (args.wait and not args.flip):
        parser.error("--wait requires --flip and a nonnegative cycle count")
    print("A B   intermediate   XOR   AND   first hit    transfers")
    for a, b in product(range(2), repeat=2):
        if a and args.wait:
            continue
        r = replay(a, b, args.word, flip=args.flip, wait=args.wait)
        pairs = " ".join(f"{x}{y}" for x, y in r.transfers)
        stamp = str(r.first) if r.first is not None else "—"
        print(f"{a} {b}        {r.intermediate}         {r.xor}     {r.carry}    {stamp:>6}       {pairs}")
    if args.digits is not None:
        sites, values = register(1, 1, args.word, args.digits)
        print("Original 11 run. Positions at time zero", sites)
        print("Stored digits every 68 ticks", *values)


if __name__ == "__main__":
    main()
