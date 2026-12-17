"""Raw orbit and all independent Latch edits in their exact finite cones."""
from itertools import product

from research.watch_head_canal.dual.watch_head_canal_dual import FLARE, launch, walk


def frame(copies: int) -> tuple[int, int, int]:
    """Packed seed above -13, positive launch rank, earlier date."""
    if copies < 1:
        raise ValueError("At least one four-bit block is required.")
    digits = [1] + [0, 1, 0, 1]*copies
    header = 1 + sum(v << (i + 1) for i, v in enumerate(digits))
    fuel = walk(header, 1)
    assert walk(fuel, 1) == header
    assert walk(fuel, 2) == fuel
    seed = (fuel << 22) + sum((FLARE >> ((25+i) % 143) & 1) << i for i in range(22))
    assert walk(seed, 2048) == seed ^ 1
    assert walk(seed, 4096) == seed
    rank = launch(9, digits)
    return seed, rank, 2*(rank - launch(0, [1, 1, 1]))


def chamber(w: int, early: bool = False, late: bool = False) -> int:
    """One common west. The two optional edits occur four ticks apart."""
    z = 0x6A08 + (w << 16)
    z ^= int(early) << 16
    z = walk(z, 4)
    z ^= int(late) << 16
    r = walk(z, 4) & 511
    assert r in (0, 256)
    return walk(r, 4) & 1


def verify(copies: int) -> tuple[int, int, int]:
    seed, rank, earlier = frame(copies)
    assert rank % 2048 == 1536
    for a, b in product((0, 1), repeat=2):
        entry = launch(0, [a, b, 1])
        w = walk(seed, (2*(672 + entry) + earlier) % 4096) & 511
        assert w == ((470, 363), (150, 359))[a][b]
        assert (w & 1, walk(w, 4) & 1) == (b, a | b)
        if b:
            assert 2*(rank - entry) == earlier + 4*(1-a)
        else:
            tail = [0, 1, 0, 1]*copies
            for k in range(10):
                assert len(tail) == 4*(copies + k*(copies-1))
                for rule in ([], [], [1], [0, 1, 0, 1]*copies):
                    if tail.pop(0):
                        tail.extend(rule)
        for e, f in product((False, True), repeat=2):
            assert chamber(w, e, f) == (b and not e and (a or not f))
    return earlier, earlier+4, 209*(earlier+12)+314


def small_replay(w: int, early: bool = False, late: bool = False) -> tuple[int | None, int | None]:
    """Run the entire stationary receiver with the live aperture at tick zero.

    The prelude, which is millions or more ticks in the Queue proof, is
    omitted here. The 12-tick local gate and downstream receiver are real.
    """
    from research.watch_head_canal.cable.watch_head_canal_cable import tick
    from research.watch_head_canal.oscillator.watch_head_canal_oscillator import KEY, RHYTHM, cold, pin, release

    t0 = 12
    p = pin(t0)
    m = p + 4
    seam = m - 16
    low = 142 + 72*t0
    width = seam - low
    due = release(t0)
    end = due + 32
    base = -end - 3
    plate = 0x6A08 + (150 << 16)
    z = (KEY << (width - 17)) + sum(
        cold(37 + i - (width-17)) << i for i in range(width-17)
    )
    for t in reversed(range(t0)):
        prev = walk(plate, t) & 3
        for i in reversed(range(width)):
            prev = (prev << 1) | (((z >> i) & 1) ^ bool(prev & 3))
        z = prev % (1 << width)
    x = sum(cold(38 + i) << (i - base) for i in range(base, low))
    x |= z << (low - base)
    x |= (0x6A08 + (w << 16)) << (seam - base)

    loss = alarm = None
    wanted = chamber(w, early, late)
    for t in range(end+1):
        if (t == 0 and early) or (t == 4 and late):
            x ^= 1 << (m+t-base)
        if t == 8:
            assert x >> (m-8-base) & 511 == 256*wanted
        if t == 12:
            assert x >> (p-17-base) & 0x1FFFF == KEY
            assert x >> (p-base) & 1 == wanted
        line = x >> (2-base) & 1
        if loss is None and line != RHYTHM >> (t % 11) & 1:
            assert line == 0
            loss = t
        if alarm is None and x >> (-2-base) & 15 == 12:
            alarm = t
        x = tick(x)
    assert loss == (due if wanted else None)
    assert alarm == (due+1 if wanted else None)
    return loss, alarm


if __name__ == "__main__":
    for m in (1, 2, 3, 10):
        print(f"{m} copies, early launch, late launch and missing high", verify(m))
    for w in (359, 363, 150, 470):
        print(f"window {w}, early/late edit pairs in 00 01 10 11 order")
        print([small_replay(w, e, f) for e, f in product((False, True), repeat=2)])
