"""Raw block writes, live gates, and recovery on one Rule 30 row."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def integer(word):
    return int(binary(word)[::-1] or "0", 2)


def bits(x, n):
    return f"{x:0{n}b}"[::-1][:n]


def past(a, b, z):
    """The supplied list starts at zero and runs to the left."""
    x = [b, a]
    for v in z[1:-1]:
        x.append(v ^ (x[-1] | x[-2]))
    return x[:len(z)]


def after(b, v):
    return ((v << 1) | b) ^ (v | (v >> 1))


def coast(x, t):
    for _ in range(t):
        x ^= (x >> 1) | (x >> 2)
    return x


def decode(x, m, t):
    """Undo t steps of right-moving evolution on a suffix of width m."""
    if min(x, m, t) < 0 or x >> m:
        raise ValueError("invalid suffix")
    for _ in range(t):
        a, b = 0, 0
        z = []
        for i in range(m-1, -1, -1):
            a, b = ((x >> i) & 1) ^ (a | b), a
            z.append(str(a))
        x = int("".join(z) or "0", 2)
    return x


@dataclass(frozen=True)
class Card:
    wait: int
    a: int
    b: int = 0
    word: str = ""

    def __post_init__(self):
        if self.wait < 0 or not {self.a, self.b} <= {0, 1}:
            raise ValueError("expected nonnegative wait and a binary gate")
        binary(self.word)

    @property
    def width(self):
        return len(self.word)+1

    @property
    def duration(self):
        return self.wait+1

    def setup(self, z):
        target = [0]+list(map(int, self.word[::-1]))+z
        y = past(self.a, self.b, target[:len(z)])
        for _ in range(self.wait):
            y = past(1-y[0], 1, y)
        return y

    def fire(self, x):
        for _ in range(self.wait):
            x = after(1, x)
        r = self.a ^ (self.b | (x & 1))
        out = (after(self.b, x) << self.width) | (r << len(self.word)) | integer(self.word)
        return x & 1, r, out


def size(cards):
    return sum(c.duration for c in cards), sum(c.width for c in cards)


def compile_left(cards, end):
    for c in reversed(cards):
        end = c.setup(end)
    return "".join(map(str, end))


def finite(cards, data):
    t, s = size(cards)
    n = 28*(s+t)
    bg = lambda i: (0xc5b27e >> (i % 28)) & 1
    tail = "".join(str(bg(-j)) for j in range(28))
    if not n:
        return Row(binary(data), 1, tail)
    # Right-moving cone from site -j-s-t to -j-s.
    local = [coast(sum(bg(i+k) << k for k in range(2*t+1)), t) & 1
             for i in range(28)]
    z = [local[(-j-s-t) % 28] for j in range(n)]
    left = compile_left(cards, z)
    return Row(left[::-1]+binary(data), 1-n, tail)


@lru_cache(maxsize=128)
def periodic(prefix, loop):
    """Compute a transient and period without seeing the input."""
    if not loop:
        raise ValueError("empty cycle")
    t, s = size(prefix+loop)
    u, z = size(prefix)
    d = t+s-u-z
    width = max(2*t, d+2*u)
    mask = (1 << width)-1
    # First t+s program sites. Farther bits follow by left permutivity.
    code = prefix + loop*((t+s)//(s-z)+1)
    left = list(compile_left(code, [0]*(t+s)))
    state = int("".join(left), 2) & mask
    first = {}
    while state not in first:
        first[state] = len(left)
        x = (coast(state << 1, t) ^ coast(state >> (d-1), u)) & 1
        state = ((state << 1) | x) & mask
        left.append(str(x))
    k = first[state]
    return "".join(left[:k]), "".join(left[k:])


def repeat(prefix, loop, data):
    low, period = periodic(tuple(prefix), tuple(loop))
    return Row(low[::-1]+binary(data), 1-len(low), period)


@dataclass(frozen=True)
class Visit:
    tick: int
    site: int
    sample: int
    answer: int
    memory: int
    width: int


def trace(cards, data):
    v, width = integer(data), len(data)
    t, s = 0, 0
    for c in cards:
        r, ans, v = c.fire(v)
        t += c.duration
        width += c.duration+c.width
        yield Visit(t, -s, r, ans, v, width)
        s += c.width


def replay(prefix, loop, data, turns=1, backend="auto", *, history=True):
    """Compare a full physical run with symbolic updates and earlier records."""
    if turns < 0:
        raise ValueError("negative visit count")
    prefix, loop = tuple(prefix), tuple(loop)
    row = repeat(prefix, loop, data) if loop else finite(prefix, data)
    cards = prefix + loop*turns
    visits = list(trace(cards, data))
    if not cards:
        return "empty", visits
    windows = {}
    for c, event in zip(cards, visits):
        t, z = event.tick, event.site
        windows[t-1, z-1, 3] = f"{c.a}{c.b}{event.sample}"
        lo = z-c.width+1
        if history:
            windows[t, lo, event.width] = bits(event.memory, event.width)
        else:
            windows[t, lo, c.width] = c.word+str(event.answer)
    chosen = sorted(windows)
    used, observed = sample(row, chosen, backend)
    for k, w in zip(chosen, observed):
        if w != windows[k]:
            raise AssertionError(("physical", k, w[:50], windows[k][:50]))

    if history:
        latest = visits[-1]
        for e in [Visit(0, 0, 0, 0, integer(data), len(data)), *visits]:
            tail = latest.memory >> (latest.width-e.width)
            if e.memory != decode(tail, e.width, latest.tick-e.tick):
                raise AssertionError(("history", e.tick))
    return used, visits



# A cycle of 14 ticks with a recurring literal gate.
GATE = (Card(6, 0, 1), Card(6, 1))


def initial(operands="101", payload=""):
    if len(binary(operands)) != 3:
        raise ValueError("supply three operands in order R,S,T")
    r, s, t = operands
    return r + "11111" + s + "0" + t + binary(payload)


def update(x):
    """The entire 14-tick physical register map."""
    return coast(0xaa5d | (x << 16), 14)


def frame(operands="101", payload=""):
    """Make the age and original data recoverable from a single later register."""
    tail = integer("0"+binary(payload)+"1")
    return initial(operands, bits(coast(tail, 14), len(payload)+2))


def unpack(x):
    """Return (age, initial three inputs, payload), with no clock or size argument."""
    if x < 0:
        raise ValueError("negative register")
    age = 0
    while x.bit_length() >= 11:
        n = x.bit_length()-9
        prev = decode(x >> 9, n, 14)
        if not prev & 1:
            inputs = "".join(str(x >> i & 1) for i in (0, 6, 8))
            data = bits(prev, n)[1:-1]
            if x != integer(frame(inputs, data)):
                break
            return age, inputs, data
        if prev & 127 != 85 or update(prev >> 7) != x:
            break
        x = prev >> 7
        age += 1
    raise ValueError("invalid framed register")



def gate_window(k):
    return 14*k, 1-2*k, 9


def gate_run(data, steps, backend="auto", *, flip=None):
    """Check the whole physical gate word at every visit, including any edit."""
    if steps < 0:
        raise ValueError("negative visit count")
    x = integer(data)
    if x & 0xbe != 0x3e:
        raise ValueError("missing initial gate interface")
    edit = None
    if flip is not None:
        k, i = flip
        if not (0 <= k < steps and i in (0, 6, 8)):
            raise ValueError("choose an existing command and operand offset 0, 6 or 8")
        edit = 14*k, 1-2*k+i
    used, raw = sample(repeat((), GATE, data), map(gate_window, range(steps+1)),
                       backend, flip=edit)
    for k, word in enumerate(raw):
        if word != bits(x & 511, 9):
            raise AssertionError(("control window", k, word, x & 511))
        if k == steps:
            break
        if flip is not None and k == flip[0]:
            if word != "111111001":
                raise ValueError("this diagnostic requires an ordinary zero answer")
            x ^= 1 << flip[1]
        answer = int(x & 0x141 != 0x101)
        y = GATE[0].fire(x)[2]
        if y & 15 != 5:
            raise AssertionError(("middle", k, y & 15))
        x = GATE[1].fire(y)[2]
        if (x & 1) != answer or raw[k+1][0] != str(answer):
            raise AssertionError(("answer", k, word, answer))
    return used, raw


def compare(distance, steps, backend="auto"):
    """A finite comparison. The two ordinary inputs differ only at 1+distance."""
    if distance < 9:
        raise ValueError("choose a position beyond the initial header")
    head = initial(payload="0"*(distance-9))
    used, lo = gate_run(head+"0", steps, backend)
    _, hi = gate_run(head+"1", steps, backend)
    k = next((i for i in range(1, steps+1) if lo[i][0] != hi[i][0]), None)
    if k is None:
        return used, None, None
    return used, k, (lo[k-1], hi[k-1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", default="101", help="three physical operands R,S,T")
    parser.add_argument("--payload", default="")
    parser.add_argument("--steps", type=int, default=20)
    parser.add_argument("--backend", default="auto")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--flip", nargs=2, type=int, metavar=("COMMAND", "OFFSET"))
    mode.add_argument("--compare", type=int, metavar="DISTANCE")
    args = parser.parse_args()
    if args.compare is not None:
        used, k, before = compare(args.compare, args.steps, args.backend)
        print(used, "input site", args.compare+1)
        if k is None:
            print("No differing result within", args.steps, "commands")
        else:
            print("Prior windows", *before)
            print("First different answer at tick", 14*k, "site", 1-2*k)
        return
    data = initial(args.bits, args.payload)
    used, words = gate_run(data, args.steps, args.backend, flip=args.flip)
    print(used, "diagnostic" if args.flip else "ordinary")
    print("Tick    Origin   Window      Next R")
    for i, (w, nxt) in enumerate(zip(words, words[1:])):
        print(f"{14*i:6}  {1-2*i:6}   {w}   {nxt[0]}")


if __name__ == "__main__":
    main()
