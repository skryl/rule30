"""Replay the Dual two-date contact gate and the shortest raw launches.

This is a local replay. The full stationary detector follows from the Lean
theorem, without a simulation of its 5,788,311,744-tick waiting interval.
"""
from research.watch_head_canal.cable.watch_head_canal_cable import ambient, source

FLARE = 0x85ADE5A420FA313A3BDF23C1CDCCA43CBE7


def walk(word: int, ticks: int) -> int:
    for _ in range(ticks):
        word = source(word)
    return word


def plate(phase: int) -> int:
    return sum(ambient(phase, i - 27) << i for i in range(29))


def image(x: int, phase: int) -> int:
    """Recover the 28 bits immediately below the early tap."""
    low = plate(phase) % (1 << 28)
    for t in (3, 2, 1, 0):
        u = walk(x, t) % 4
        for j in reversed(range(28)):
            u = (u << 1) | ((low >> j & 1) ^ bool(u & 3))
        low = u % (1 << 28)
    return low + (x << 28)


def passed(x: int, phase: int) -> bool:
    old = image(x, phase)
    new = old ^ (1 << 28)
    assert walk(old, 4) % (1 << 29) == plate(phase)
    return (walk(old, 14) ^ walk(new, 14)) % 512 == 256


def verify() -> tuple[int, int, int]:
    cases = [x for x in range(1, 512, 2) if walk(x, 4) & 1]
    assert all(passed(x, 1) or passed(x, 2) for x in cases)
    return len(cases), sum(passed(x, 1) for x in cases), sum(passed(x, 2) for x in cases)


def launch(j: int, tape: list[int]) -> int:
    total = 0
    for bit in reversed(tape):
        total = 4 + 2*bit + 8*total
    return (1 + total) << j


def shortest() -> dict[str, int]:
    """Replay all three inputs of length three and the local edit."""
    address = 9
    rank = launch(address, [1, 0, 1, 0, 1])
    low = 128
    seed = (0x34 << low) + sum(
        (FLARE >> ((47-low+i) % 143) & 1) << i for i in range(low))
    assert walk(seed, 2) >> low == 0x34
    assert walk(seed, 1) >> (low + 1) == 0b10101
    half = 2 << (address + 1)
    tap = (walk(seed, half) ^ seed).bit_length() - 1
    assert tap >= 0 and walk(seed, 2*half) >> tap == seed >> tap

    def window(age: int) -> int:
        return (walk(seed, 2*age % (2*half)) >> tap) % 512

    def f(i: int) -> int:
        return window(rank - 16 + 2*i) & 1

    skew = next(i for i in reversed(range((24 << (address-3)) + 1))
                if f(i+8)*f(i+9) and not f(i)*f(i+1))
    x = window(rank + 2*skew)
    phase = 1 if passed(x, 1) else 2
    assert passed(x, phase)
    epoch = 2*(rank - launch(0, [0, 1, 1]))
    for a, b in ((0, 1), (1, 1), (f(skew), 0)):
        tape = [a, b, 1]
        entry = launch(0, tape)
        for rule in ([], [1], [0, 1, 0, 1]):
            if tape.pop(0):
                tape.extend(rule)
        assert tape[0] == b
        assert window(entry + epoch//2 + 2*skew) & 1 == b
        if b:
            assert 2*(rank-entry) == epoch - 4*a
            assert window(rank + 2*skew) == x
        else:
            for _ in range(32):
                assert tape == [0, 1, 0, 1]
                for rule in ([], [], [1], [0, 1, 0, 1]):
                    if tape.pop(0):
                        tape.extend(rule)
    return dict(tap=9-low+tap, skew=skew, negative=f(skew), profile=x,
                phase=phase, early=epoch-4, late=epoch, pin=159+104*(epoch+16),
                miss=209*(epoch+16)+314)


if __name__ == "__main__":
    print("profiles, phase 1, phase 2", verify())
    print(shortest())
