"""Literal cyclic-tag checks for the two five-rule block obstructions.

The eight-rule table uses the supplied short payload for all replays.
Only the Lean theorems specialize the large universal payload.
"""
from collections import deque
from itertools import product

FIVE = ("10000", "00100", "01000", "0", "00110")
LETTER = ("10000000", "01000000")


def eight(payload):
    """The table Shape.table P in program order."""
    a, b = "001000000000", "000100000000"
    long_word = "".join(("00100000", "00010000")[int(x)] for x in payload) + "0000"
    return a, b, *LETTER, a, long_word, "", ""


class Queue:
    """Single-command FIFO with absolute command count and lineage labels."""

    def __init__(self, rules, bits):
        self.rules = rules
        self.cells = deque((b, 0) for b in bits)
        self.clock = self.highs = 0

    def step(self):
        bit, label = self.cells.popleft()
        if bit == "1":
            word = self.rules[self.clock % len(self.rules)]
            self.cells.extend((b, label) for b in word)
            self.highs += 1
        self.clock += 1

    def run(self, count):
        for _ in range(count):
            self.step()

    @property
    def bits(self):
        return "".join(b for b, _ in self.cells)

    def snapshot(self):
        r = len(self.rules)
        groups = [[], []]
        for t, (b, label) in enumerate(self.cells, self.clock):
            if b == "1":
                groups[label].append(t % r)
        return (self.clock + len(self.cells)) % r, tuple(groups[0]), tuple(groups[1])


def load(write, left, right):
    """Install the requested ordered high positions as actual tape cells."""
    q = Queue(FIVE, "")
    for label, group in enumerate((left, right)):
        for r in group:
            q.cells.extend([("0", label)] * ((r - len(q.cells)) % 5))
            q.cells.append(("1", label))
    q.cells.extend([("0", 1)] * ((write - len(q.cells)) % 5))
    return q


def snapshots(write, a, u, v, b, count, sweeps):
    q = load(write, a + u * count, v * count + b)
    yield q.snapshot()
    for _ in range(sweeps):
        q.run(len(q.cells))
        yield q.snapshot()


def weave(word):
    return "".join(LETTER[int(x)] for x in word)


def messages(n, both=False):
    """All requested packets and expected replies, low digit first."""
    for digits in product(range(4 if both else 2), repeat=n):
        query, answer = "", ""
        for d in digits:
            query += ("10", "01")[d % 2] + (("10", "01")[d // 2] if both else "00") + "0000"
            answer += "00" + ("10", "01")[d % 2] + "0" * 8
            if both:
                answer += ("10", "01")[d // 2] + "0" * 6
        yield query, answer


def burst(payload, n, m):
    """Two literal generations to phase four, followed by 8n commands."""
    logical = "1" * n + "0" * (m + 1)
    q = Queue(eight(payload), weave("".join(x + "0" for x in logical) + "1"))
    for _ in range(2):
        q.run(len(q.cells))
    initial = q.clock, q.bits
    q.run(8 * n)
    return initial, (q.clock, q.bits)


def direct(bits, zero=0, one=1):
    return tuple(one if x == "1" else zero for x in bits)


def menu(query, answer, tail):
    """A single choice. Its right flank explicitly preloads the answer."""
    q = load(0, direct(query + tail + answer, one=2), ())
    q.run(len(q.cells))
    _, left, right = q.snapshot()
    return left + right


def main():
    for both in False, True:
        rows = list(messages(2, both))
        for query, answer in rows:
            q = Queue(eight("0101"), query + "011")
            q.run(len(query))
            assert q.bits == "011" + answer
            assert menu(query, answer, "011") == direct(query + q.bits)
        print(f"{len(rows)} messages, {len(rows)} single-sweep choices")
    for m in (5, 25, 125):
        (t, w), (s, v) = burst("0101", 1, m)
        print(f"m={m}, commands {t} to {s}, lengths {len(w)} to {len(v)}, "
              f"identity-code pop lower bound {max(0, m - 60 + 1)}")


if __name__ == "__main__":
    main()
