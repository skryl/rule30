"""An interior Rule 30 control head, its word inverse and ordinary-row replay."""

from collections import Counter

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

HEADER = "10001111000"
PROGRAM = {"high": "0000000", "ready": "0000010", "clear": "0000001"}


def load(payload):
    return HEADER + binary(payload) + "1"


def trim(word):
    i = 0
    while word.startswith("01", i):
        i += 2
    return i // 2, word[i:]


def tick(word):
    """Return the number of newly settled pairs and the new active word."""
    n = int(word[::-1] or "0", 2)
    value = ((n << 1) | 1) ^ (n | (n >> 1))
    return trim(format(value, f"0{len(word)+1}b")[::-1])


def back(word):
    """The preceding canonical word, independent of elapsed time and position."""
    c = r = 0
    rev = []
    for bit in reversed("0101" + word):
        c, r = int(bit) ^ (c | r), c
        rev.append(str(c))
    if rev.pop() != "1":
        raise AssertionError("invalid left edge")
    return trim("".join(reversed(rev)))[1]


def decode(word, limit):
    """Off-line audit. Stop on the first original load, within a supplied bound."""
    for t in range(limit + 1):
        if word.startswith(HEADER) and word.endswith("1"):
            return t, word[len(HEADER):-1]
        word = back(word)
    return None


def route(word):
    """Classify the next exit at a 00 10 instruction."""
    if not (word + "0000").startswith("0010"):
        raise ValueError("expected a 00 10 instruction")
    a, b, c = (word + "0000")[4:7]
    if a == "1" or b == c == "0":
        return "high"
    return "ready" if b == "1" else "clear"


def check(word):
    """Check one ready instruction and its first move against the closed table."""
    w = word + "000000"
    if w[:2] != "00":
        raise ValueError("expected a 00 head")
    cd = w[2:4]
    follows = "1" in w[4:6]
    delay = {"00": 2, "01": 6, "10": 4, "11": 8 if follows else 4}[cd]
    cur = word
    for i in range(1, delay + 1):
        jump, cur = tick(cur)
        if (jump > 0) != (i == delay):
            raise AssertionError((word, delay, i, jump))
        if i == 2 and cd != "00":
            new = {"01": "10", "10": "00", "11": "0" + str(int(follows))}[cd]
            if (cur + "0000")[:4] != "00" + new:
                raise AssertionError((word, cur))
    if cd == "10":
        kind = route(word)
        valid = {
            "high": jump == 1 and (cur + "000").startswith("110"),
            "ready": jump == 1 and (cur + "00").startswith("00"),
            "clear": jump == 2,
        }
        if not valid[kind]:
            raise AssertionError((kind, word, jump, cur))
    return delay


def replay(payload, steps, backend="auto"):
    """Compare the entire interval and both flanks on every ordinary tick."""
    if steps < 0:
        raise ValueError("negative horizon")
    word = load(payload)
    row = Row(word, 1, left="10", right="0")
    windows = [(t, -2, len(row.data) + t + 5) for t in range(steps + 1)]
    engine, observed = sample(row, windows, backend)
    pairs = 0
    exits = Counter()
    for t, cells in enumerate(observed):
        if cells != "101" + "01" * pairs + word + "00":
            raise AssertionError((t, pairs, word, cells))
        if word.startswith("0010") and t + 4 <= steps:
            check(word)
            exits[route(word)] += 1
        if t < steps:
            jump, word = tick(word)
            pairs += jump
    if decode(word, steps) != (steps, payload):
        raise AssertionError("reverse walk failed")
    return engine, pairs, word, exits


def stock(n, bit, body):
    if n < 0 or bit not in (0, 1):
        raise ValueError("invalid count or branch bit")
    return "0" * (4 * n + 2) + "110" + str(bit) + binary(body)


def launch(m, bit, payload):
    """A common eleven-bit neighborhood leads to one of two late delays."""
    if m < 0 or bit not in (0, 1):
        raise ValueError("invalid block count or branch bit")
    return ("1000111010" + "001010" * (2 * m) + "00101011100"
            + str(bit) + "00" + binary(payload) + "1")


def grow(bit, body):
    def sweep(pin, data):
        cells = list(map(int, "0" + str(pin) + data + "00"))
        return "".join(str(a ^ (b | c)) for a, b, c in zip(cells, cells[1:], cells[2:]))

    return sweep(1 - bit, sweep(bit, body))


def count_replay(n, bit, payload, backend="auto"):
    """Check all decrements, every test site and the first move at zero."""
    body = binary(payload) + "1"
    word = stock(n, bit, body)
    width = len(word)
    delay = 8 if bit else 4
    row = Row(word, 1, left="10", right="0")
    windows = [(t, -2, width + t + 5) for t in range(2 * n + delay + 1)]
    engine, observed = sample(row, windows, backend)
    pairs = 0
    for t, cells in enumerate(observed):
        if cells != "101" + "01" * pairs + word + "00":
            raise AssertionError((t, pairs, word, cells))
        if t <= 2 * n and t % 2 == 0:
            k = t // 2
            if pairs != k or word != stock(n - k, bit, body):
                raise AssertionError((t, pairs, word, body))
            if int(cells[t + 5]) != (k == n):
                raise AssertionError("wrong zero-test bit")
            if k < n:
                body = grow(bit, body)
            elif int(cells[t + 8]) != bit or check(word) != delay:
                raise AssertionError("wrong delay at zero")
        if t >= 2 * n and (pairs > n) != (t == 2 * n + delay):
            raise AssertionError("incorrect exit")
        if t < 2 * n + delay:
            jump, word = tick(word)
            pairs += jump
    return engine, delay, body


def launch_replay(m, bit, payload, extra=128, backend="auto"):
    """Replay the count, the selected exit and subsequent live operations."""
    if extra < 0:
        raise ValueError("negative horizon")
    word = launch(m, bit, payload)
    n = 3 * m + 1
    zero = 4 + 2 * n
    delay = 8 if bit else 4
    horizon = zero + delay + extra
    row = Row(word, 1, left="10", right="0")
    windows = [(t, -2, len(word) + t + 5) for t in range(horizon + 1)]
    engine, observed = sample(row, windows, backend)
    pairs = 0
    exits = Counter()
    for t, cells in enumerate(observed):
        if cells != "101" + "01" * pairs + word + "00":
            raise AssertionError((t, pairs, word, cells))
        if 4 <= t <= zero and t % 2 == 0:
            k = (t - 4) // 2
            if k == 0:
                body = word[4 * n + 6:]
            if pairs != 5 + k or word != stock(n - k, bit, body):
                raise AssertionError("bad launch, count or body")
            if int(cells[2 * k + 15]) != (k == n):
                raise AssertionError("incorrect zero test")
            if k < n:
                body = grow(bit, body)
            elif int(cells[2 * k + 18]) != bit or check(word) != delay:
                raise AssertionError("incorrect selected delay")
        if zero <= t <= zero + delay and (pairs > 5 + n) != (t == zero + delay):
            raise AssertionError("incorrect exit")
        if word.startswith("0010") and t + 4 <= horizon:
            check(word)
            exits[route(word)] += 1
        if t < horizon:
            jump, word = tick(word)
            pairs += jump
    for _ in range(horizon):
        word = back(word)
    if word != row.data:
        raise AssertionError("failed to recover the initial patch")
    return engine, zero, delay, len(body), exits


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload", nargs="?", default="")
    parser.add_argument("--steps", type=int, default=512)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--count", type=int)
    parser.add_argument("--launch", type=int)
    args = parser.parse_args()
    if args.launch is not None:
        for bit in (0, 1):
            report = launch_replay(args.launch, bit, args.payload, args.steps, args.backend)
            engine, zero, delay, width, exits = report
            print(f"{engine}  zero_tick={zero}  bit={bit}  delay={delay}  body={width}")
            print(" ".join(f"{p}={exits[p]}" for p in PROGRAM))
        raise SystemExit
    if args.count is not None:
        for bit in (0, 1):
            engine, delay, body = count_replay(args.count, bit, args.payload, args.backend)
            print(f"{engine}  zero_tick={2*args.count}  bit={bit}  delay={delay}  body={len(body)}")
        raise SystemExit
    engine, pairs, final, exits = replay(args.payload, args.steps, args.backend)
    print(f"{engine}  time={args.steps}  first_site={2*pairs+1}  width={len(final)}")
    print(" ".join(f"{p}={exits[p]}" for p in PROGRAM))
