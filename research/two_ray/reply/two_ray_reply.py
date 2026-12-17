"""One-site overrides of a physical two-counter zero decision.

A transition takes a snapshot just AFTER 14 ticks. The program, both
registers and target label are read using this snapshot alone. A lazy
prefix represents the otherwise enormous row on later instructions.
"""
import argparse

from research.two_ray.overview.two_ray import State, advance, send
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_ray.short.two_ray_short import encode, install, read


def post_test(origin, t, flip=False):
    """Measure the real row, with an optional one-bit diagnostic edit."""
    if t == 0 and origin.seed is not None:
        # For the first real post-test row all 14 updates are cheap.
        # This also allows a full-row comparison beyond the carry prefix.
        mask = (2 << (origin.width+28))-1
        return Orbit(advance(origin.seed, 14, mask) ^ (int(flip) << 9))
    return Orbit.projected(origin.width+2*(t+14),
                           lambda d: origin.bit(t+14, d) ^ (flip and d == 9))


def recover(post):
    """Reconstruct the pre-test row greedily, ignoring only the answer site."""
    bits, n = 0, 0

    def source(d):
        nonlocal bits, n
        while n <= d:
            if n != 9:
                # The contribution of the unknown site is its own XOR.
                ahead = advance(bits, 14, (2 << n)-1)
                original = post.source(n) ^ ((ahead >> n) & 1)
                bits |= original << n
            n += 1
        return (bits >> d) & 1

    return Orbit.projected(post.width-28, source)


def respond(post):
    """Return the decoded old state and delay to the next actual checkpoint."""
    prior = recover(post)
    table, state, rom, bits = read(prior, 0)
    if bits[6]:
        return table, state, None, None
    zero = post.source(9)
    out = send(table, bits, zero)
    delay = post.phase(out[:7]+rom+out[7:], 1)
    return table, state, zero, delay


def observe(orbit, flips=()):
    """Successive decisions. The entire iterable of edits is diagnostic only."""
    flips = frozenset(flips)
    t = elapsed = i = 0
    while True:
        post = post_test(orbit, t, i in flips)
        table, state, zero, delay = respond(post)
        yield elapsed, table, state, zero
        if delay is None:
            return
        if i in flips:
            orbit, t = post, delay
        else:
            t += 14+delay
        elapsed += 14+delay
        i += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--flip", type=int, action="append", default=[])
    args = parser.parse_args()
    program = (("decX", 0, 1), ("halt",))
    row = install(encode(program, State(0, 1, 1)))
    for time, _, s, answer in observe(Orbit(int(row.data, 2)), args.flip):
        print(time, s, answer)
