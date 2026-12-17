"""Full-margin Rule 30 replays for the two successive writes to Reed."""

from functools import lru_cache
from itertools import product

from research.hidden_tile.mast.hidden_tile_mast import CLOCK, SIGNAL, covers, step, wall

RESET = 4102
RESTORED = 4225
WIDTH = 24220
PERIOD = 728
CHANGES = 0x6E03FF77FDDFF77FDDFF77FD7F4037F
GUARD = 0x1F800000000000000000000003FC00
SAMPLES = 5200
LOCK = (210, 476, 98, 112)


@lru_cache(maxsize=1)
def pulse_wall():
    """Compute the finite western patch and check the periodic exterior."""
    a = CLOCK * ((1 << RESET) - 1) // ((1 << 14) - 1)
    a |= CHANGES << RESET
    a |= CLOCK << RESTORED
    b = GUARD << RESET
    west = 0
    for i in range(WIDTH + PERIOD):
        if i == WIDTH:
            anchor = (a, b)
        if i < WIDTH:
            west = (west << 1) | (a & 1)
        # The fourteen-bit suffix is periodic in time.
        turn = (a >> 1) | (((a >> RESTORED) & 1) << (RESTORED + 13))
        a, b = turn ^ (a | b), a
    assert (a, b) == anchor
    return west


def seed(a, b):
    d = 24 if a else 21
    fuel = 0x1E5F68EC78 ^ (a << 32) ^ ((1-b) << d)
    return 0x73A486029C7 | (fuel << 45)


def replay(a, b, first, last, delay, edit=None, reset=True):
    # All cells that could reach a monitored position are represented.
    # No value is supplied at a boundary during the evolution.
    if reset:
        zero, west = WIDTH, pulse_wall()
    else:
        zero = SAMPLES + 4
        west = wall(zero)
    x = west | (seed(a, b) << zero)
    reports = []
    available = covers(last)
    gate = RESTORED + delay if reset else 700
    for t in range(SAMPLES):
        if edit is not None and t == edit[0]:
            x ^= 1 << (zero + edit[1])
        z = x >> zero
        if (z >> 5) % (1 << 19) == SIGNAL:
            reports.append(t)
        if 700 <= t <= RESET and t % 14 == 0:
            assert z & 1 == first
        if t >= gate:
            state = ((t-gate) % 14, z % (1 << (32 if last else 13)))
            assert state in available
        x = step(x)
    if reset:
        expected = list(range(275, 4112, 14)) if first else []
        if last:
            expected.extend(range(gate + 9, SAMPLES, 14))
        assert reports == expected
    else:
        assert [t for t in reports if t >= gate] == (
            list(range(gate + 9, SAMPLES, 14)) if last else []
        )
    label = "ordinary" if edit is None else f"flip{edit}"
    if not reset:
        label = "unmodified Mast wall"
    late = next((t for t in reports if t > 4111), None)
    print(f"{a}{b}", label, "memory", first, last, "first late report", late)


def main():
    for a, b in product(range(2), repeat=2):
        replay(a, b, a, b, LOCK[2*a+b])
        replay(a, b, a, a, 0, reset=False)
    for a in (0, 1):
        replay(a, 1, a, 0, (14, 98)[a], ((6, 2)[a], (72, 71)[a]))
        replay(a, 1, a, 0, (602, 98)[a], ((790, 786)[a], 849))
    replay(1, 0, 0, 0, 238, (0, 77))
    replay(1, 1, 0, 1, 476, (0, 77))


if __name__ == "__main__":
    main()
