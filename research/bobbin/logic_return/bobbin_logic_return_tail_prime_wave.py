"""Exact finite induction for the reverse clock boundary of the 48-ray body.

Time runs backward only in the stock constructor. The local inverse of
Rule 30 in the moving frame is triangular from low to high ray number.
Trit strings in this file are in reverse chronological order.
"""

from collections import deque

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_pilot as pilot

CLOCK = prime.Q[::-1]
START = CLOCK[:8]
SLOTS = 12
MASK = (1 << SLOTS)-1


def cells(word):
    """Return the raw bits of passive fields, smallest ray first."""
    bits = []
    for key in word:
        size, value = prime.FIELDS[int(key)]
        bits.append(f"{value:0{size}b}"[::-1])
    return "".join(bits)


BODY = cells("010")


def rewind(bits, incoming):
    """Send the given trits through a raw field in reverse time."""
    raw = []
    for bit in bits:
        x, out = int(bit), []
        for c in incoming:
            x ^= int(c != "0")
            out.append("2" if x else "1" if c == "2" else "0")
        incoming = "".join(out)
        raw.append(str(x))
    return incoming, "".join(raw)


def initial():
    """The seed is given four ticks earlier than the passive body."""
    past, _ = rewind(pilot.SEED, (CLOCK*2)[4:21])
    trace, _ = rewind(BODY, CLOCK[:4]+past)
    if not trace.startswith(START):
        raise ValueError("first body has the wrong phase")
    return trace[len(START):]


def _xor_prefix(t):
    """Inclusive prefix XOR on 12 temporal slots, least significant first."""
    for k in (1, 2, 4, 8):
        t ^= t << k
    return t & MASK


_SCAN = tuple(tuple(_xor_prefix(x) ^ (b*MASK) for x in range(MASK+1)) for b in (0, 1))


def _first(bit):
    """All outputs after one ray and 3^12 possible earlier input strings.

    Pack the nonzero and high trit masks A,H as A + 4096 H. At a ray
    the sequence x of new bits can be anything. The incoming nonzero mask
    is determined by the changes of x. The incoming high mask is any
    subset of that change mask. Its only visible effect is where x is 0.
    """
    for x in range(MASK+1):
        optional = ((x << 1) | bit) & ~x & MASK
        v = optional
        while True:
            yield (x << SLOTS) | x | v
            if v == 0:
                break
            v = (v-1) & optional


def _advance(bit, inputs):
    """Exact image of a set of temporal inputs through one more ray."""
    lookup = _SCAN[bit]
    return {(x << SLOTS) | x | (v >> SLOTS)
            for v in inputs for x in (lookup[v & MASK],)}


def _unpack(v):
    return "".join(str(((v >> i) & 1)+((v >> (i+SLOTS)) & 1)) for i in range(SLOTS))


def closure():
    """Derive the closed residual set, checking the extra clock period.

    A state u means the backward trace has prefix CLOCK^k START u.
    Passing one body preserves CLOCK^k and produces CLOCK START v,
    where v stays in the closed set for all earlier trits.
    """
    if rewind(BODY, CLOCK) != (CLOCK, BODY):
        raise ValueError("body is not passive")
    base = initial()
    queue, result = deque([base]), {}
    cache = {}

    def images(bits):
        # Share the first few rays, where most input words are still distinct.
        for i, c in enumerate(bits):
            key = bits[:i+1]
            if key in cache:
                values = cache[key]
            else:
                values = set(_first(int(c))) if i == 0 else _advance(int(c), values)
                if i < 5:
                    cache[key] = values
        return values

    seen = {base}
    while queue:
        u = queue.popleft()
        out, bits = rewind(BODY, START+u)
        if not out.startswith(CLOCK+START) or len(u) != 13:
            raise ValueError(("lost clock period", u, out))
        successors = {out[-1]+_unpack(v) for v in images(bits)}
        queue.extend(sorted(successors-seen))
        seen.update(successors)
        result[u] = successors
    return result


if __name__ == "__main__":
    graph = closure()
    print(len(graph), "residuals,", sum(map(len, graph.values())), "transitions")
