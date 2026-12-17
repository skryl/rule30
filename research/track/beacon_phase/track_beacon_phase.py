"""One swapped-counter pair, checked on the actual fixed Script tapes.

The full binary words are concatenation DAGs. Positional maps can be
computed on each node, even for the 12,885,098,496-bit common payload.
The moving Rule 30 check uses only the Beacon strip near its right edge.
"""
from functools import cache
from typing import NamedTuple

from research.double_relay.bobbin_script_deck.double_relay_bobbin_script_deck import Layout, State, initial, rows, tape
from research.track.beacon.track_beacon import bias, distance, walk

COMPARE = (("decY", 1, 2), ("decX", 0, 3), ("incY", 2), ("halt",))
PERIOD = 29
PRECISION = 18
MODULUS = PERIOD << PRECISION


def series(r, count, m):
    """Sum r**i for i below count, with no modular division."""
    if count < 0 or m <= 0:
        raise ValueError("expected nonnegative length and positive modulus")
    total, block = 0, 1
    while count:
        if count & 1:
            total = (total*r+block) % m
        block = block*(1+r) % m
        r = r*r % m
        count //= 2
    return total


def payload(layout, r, m):
    """Sum P[i]*r**i from strided runs in the exact common payload."""
    answer = 0
    for lane, (stride, offset) in layout.lanes.items():
        per = pow(r, stride, m)
        for symbol in layout.symbols:
            # The all-high before lane at 0 is contained in odd at 0.
            if not layout.ok(lane, symbol) or (lane == "before" and symbol == 0):
                continue
            j = (offset-symbol) % stride
            for count in layout.payload(lane, symbol):
                if count > 0:
                    answer = (answer+pow(r, j, m)*series(per, count, m)) % m
                j += abs(count)*stride
    return answer


def radix(layout, words, base, low, delta, m):
    """Sum (low+delta*b[i])*base**i after Weave's full eight-bit framing."""
    step = pow(base, 8, m)
    # Zeros become 10000000. A one moves the high one slot further.
    zero = (low*series(base, 8, m)+delta) % m
    diff = delta*(base-1)
    p = payload(layout, step, m)

    @cache
    def ones(w):
        if not w.blocks:
            return 0
        if not w.children:
            return p*series(pow(step, layout.N, m), w.blocks, m) % m
        result = 0
        for c in reversed(w.children):
            result = (ones(c)+pow(step, c.bits, m)*result) % m
        return result

    return tuple((zero*series(step, w.bits, m)+diff*ones(w)) % m for w in words)


class Snapshot(NamedTuple):
    start: State
    at_branch: State
    raw_length: int
    beacon_age: int
    queue_value: int
    span_value: int
    checksum: int
    strip: int


def replay(x=6, y=30):
    layout = Layout(rows())
    starts = (State(0, y, x), State(0, x, y))
    words = tuple(initial(layout, 0, (s.x, s.y, s.pc), tape(COMPARE)) for s in starts)
    beacon = radix(layout, words, 8, 2, 16384, MODULUS)
    queue = radix(layout, words, 8, 4, 2, MODULUS)
    span = radix(layout, words, 2, 1, 1, MODULUS)
    checks = radix(layout, words, 5, 0, 1, 17)
    suffix = (4*series(8, layout.N, MODULUS)+2*payload(layout, 8, MODULUS)) % MODULUS
    width = distance(PRECISION-1)+1
    mask = (1 << width)-1
    for i, start in enumerate(starts):
        end = start
        # The earlier state enters label 2 forever. The later one halts at 3.
        for _ in range(2*min(x, y)+2):
            end = end.step(COMPARE)
        length = 8*words[i].bits
        a = (bias(0, PRECISION)+beacon[i]+32768*pow(8, length, MODULUS)*suffix) % MODULUS
        strip = walk(3, a % (1 << PRECISION)) & mask
        yield Snapshot(start, end, length, a, queue[i], span[i], checks[i], strip)


if __name__ == "__main__":
    print("positional modulus", MODULUS, "phase", PERIOD, "digest modulus", 17)
    print("moving strip", -distance(PRECISION-1), "through 0")
    for sample in replay():
        print(sample)
