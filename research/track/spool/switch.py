"""First two dependent passes of an arbitrary even eight-rule payload.

Recover ordinary Rule 30 cells at 12 and 11 ticks before a repeated
prefix. Each selected letter is moved to the front in order, with a
fixed high in its old register. A literal tag interpreter checks the
readout after it has been assembled.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.track.spool.second import start, transfer
from research.track.spool.track_spool import RULES, X, Y

STOCK = (1, 1, 1, 0, 0)*2
PRE = (0, 0, 0, 1, 1, 1, 1, 1, 1, 0) + STOCK*3


@dataclass(frozen=True)
class Lane:
    core: tuple
    panel: tuple

    def literal(self):
        """One ordinary update at the two distinct literal pins."""
        low = self.core[2] ^ (self.core[1] | self.core[0])
        high = self.panel[2] ^ (self.panel[1] | self.panel[0])
        return low, high


def layout(word):
    if any(c not in "01" for c in word):
        raise ValueError("Expected a binary input")
    n = len(word)
    if not n:
        return 0, 0, "", []
    h = (n & -n).bit_length()-1
    t = (n >> h)//2
    active = list(range(2 << h, n, 4 << h))
    reserve = list(word)
    locations = [1+len(active)+i for i in range(n)]
    for j, i in enumerate(active):
        reserve[i] = "1"
        locations[i] = j+1
    first = str(t % 2)
    bits = first + "".join(word[i] for i in active) + "".join(reserve)
    return h, t, bits, locations


def capacity(payload):
    return (8*len(payload)+12)*(len(payload)+1)**2


def stock(state, r, literal):
    next_state, row = transfer(state, STOCK*(r if literal else 1))
    if next_state != state or row != row[:10]*(r if literal else 1):
        raise AssertionError("Failed stock invariant")
    return row[:10]


@lru_cache(None)
def compact(state, bit):
    state, _ = transfer(state, PRE)
    stock(state, 1, False)
    state, body = transfer(state, (1, 1, bit, 0, 0) + STOCK*3)
    return state, Lane(body, stock(state, 1, False))


def panels(bits, r, literal=False):
    s = start()[:12]
    result = []
    for bit in map(int, bits):
        if literal:
            s, _ = transfer(s, PRE)
            stock(s, r, True)
            s, body = transfer(s, (1, 1, bit, 0, 0) + STOCK*3)
            row = Lane(body, stock(s, r, True))
        else:
            s, row = compact(s, bit)
        result.append(row)
    return result


def rules(payload):
    if not payload or len(payload) % 2 or any(c not in "01" for c in payload):
        raise ValueError("Use a nonempty even-length binary payload")
    return RULES[:5] + ("".join(Y[int(b)] for b in payload)+"0000", "", "")


def epoch(table, tape, phase):
    queue = deque(tape)
    for _ in range(len(queue)):
        if queue.popleft() == "1":
            queue.extend(table[phase])
        phase = (phase+1) % 8
    return "".join(queue), phase


def script(table, phase, y, w):
    return "".join(table[4*phase+int(b)] if y else X[int(b)] for b in w)


def slot(mask, mark, pad):
    # Each mask position has a separately assigned copy or padding tap.
    word = "".join(str(mark if bit == "1" else pad) for bit in mask)
    return word if "1" in word else ""


def template(payload, phase, incoming):
    """Fixed output bank for a copy of P with this incoming scan bit."""
    chosen = payload[incoming::2]
    if phase:
        return "".join(payload if b == "1" else "0" for b in chosen)
    return chosen


def observe(payload, n, h, t, locations, rows, i):
    table = rules(payload)
    k, y = divmod(i, 2)
    if not n:
        return "", 0
    count = (t+1)//2
    p = t % 2
    if k <= h+2:
        if k == h+2:
            f = p
            indices = range(1, count+1)
            choices = ("0", payload)
        else:
            f = int(k == h+1)
            indices = locations[::1 << k]
            choices = ("0", "1")
        masks = [script(table, f, y, option) for option in choices]
        # Padding is east of the patched region, on known low rays.
        words = [slot(mask, bit, 0) for j in indices
                 for mask, bit in zip(masks, rows[j].literal())]
    else:
        f = rows[count].core[2]
        masks = [(5, template(payload, p, 1)), (4, template(payload, p, 0)), (0, "0")]
        words = [slot(script(table, f, y, word), row.panel[pin], row.panel[1])
                 for row in rows[1:count+1] for pin, word in masks]
    return "".join(words), 4*f


def replay(payload, word, *, literal=False):
    table = rules(payload)
    h, t, bits, locations = layout(word)
    r = 3*capacity(payload)+1
    rows = panels(bits, r, literal)
    expected = "".join(X[int(b)] for b in word), 0
    width = (75+20*r)*len(bits)
    for i in range(2*h+8):
        actual = observe(payload, len(word), h, t, locations, rows, i)
        if actual != expected:
            raise AssertionError((payload, word, i, expected, actual))
        offset = 11 if i <= 2*h+5 or not word else 12
        yield i, width+i, offset, actual
        expected = epoch(table, *expected)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", help="nonempty even-length binary word")
    parser.add_argument("word", help="literal binary input")
    parser.add_argument("--literal", action="store_true", help="scan every physical stock site")
    args = parser.parse_args()
    try:
        rules(args.payload)
        h, t, bits, locations = layout(args.word)
    except ValueError as error:
        parser.error(str(error))
    if args.word:
        print(f"h={h}  t={t}  programmed lanes {bits}")
        print("Literal locations", *locations)
    for i, exponent, offset, (tape, phase) in replay(args.payload, args.word, literal=args.literal):
        print(f"pass {i:2}   tick 30*2^{exponent}-{offset}   phase {phase}   {len(tape)} bits")


if __name__ == "__main__":
    main()
