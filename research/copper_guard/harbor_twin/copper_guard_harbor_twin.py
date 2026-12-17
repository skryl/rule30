"""Matched physical starts and two independent fifth-return interventions."""

from research.compass.four.compass_four import COUNTER, TICKS, WIDTH, state, step
from research.copper_guard.harbor.copper_guard_harbor import LEFT, TRANSFER, BLOCK, Trial, offset
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row

HEAD = 59
LINK = HEAD + TRANSFER
PREFIX = 0x3E13341F35FB173


def initial(b):
    if b not in (0, 1):
        raise ValueError("expected a literal bit")
    return Row(f"{PREFIX:058b}"[::-1] + state(COUNTER, 8 + 4*b), 1, LEFT, "0")


def replay(b, *, flip=False, through=20000, backend="auto"):
    row = initial(b)
    edit = (TRANSFER, LINK) if flip else None
    used, hit = first(row, "00", through, backend, site=1, vertical=True, flip=edit)
    windows = [(t, HEAD + t, WIDTH) for t in range(0, through + 1, TICKS)]
    windows.extend((t, 1, 33) for t in range(0, through + 1, 10))
    windows.sort()
    _, raw = sample(row, windows, backend, flip=edit)
    moving = 8 + 4*b
    returns = []
    seal = expected = None
    for (t, i, _), bits in zip(windows, raw):
        if i == 1:
            v = int(bits[::-1], 2)
            if seal is None and v % 2**31 == BLOCK and v >> 31:
                seal = t
            lag = offset(v % 32)
            if lag < 10 and t + lag <= through:
                if seal is not None:
                    raise AssertionError(("break after seal", t, seal))
                if expected is None:
                    expected = t + lag
        else:
            if bits != state(COUNTER, moving):
                raise AssertionError(("bad moving program", t, moving, bits))
            returns.append(moving)
            if t == TRANSFER:
                if moving != 7*b or int(bits[0]) != b:
                    raise AssertionError(("wrong generated C", b, bits))
                moving ^= int(flip)
            moving = step(COUNTER, moving)
    if hit != expected:
        raise AssertionError(("wrong first 00", expected, hit))
    return Trial(used, hit, seal, tuple(returns))


if __name__ == "__main__":
    for edited in (False, True):
        for raw in (0, 1):
            r = replay(raw, flip=edited)
            mode = "diagnostic" if edited else "ordinary"
            print(f"{r.backend} {mode} B={raw}, C={raw ^ int(edited)}, "
                  f"first 00 {r.hit}, first seal {r.seal}")
