"""A passive 00 alarm and a moving 0x4111 program on one Rule 30 row."""

from dataclasses import dataclass

from research.compass.four.compass_four import COUNTER, RAYS, TICKS, WIDTH, state, step
from research.general.orbits.orbits import first, sample
from research.quick.jump.quick_jump import PERIOD
from research.general.rule30.rule30 import Row

LEFT = "".join(map(str, PERIOD))
HEAD = 39
TRANSFER = 5 * TICKS
PREFIX = 0x24235fb173
BLOCK = 0x635fb173
END = 20000


def initial(d=0):
    if d not in (0, 1):
        raise ValueError("expected one bit")
    return Row(f"{PREFIX:038b}"[::-1] + state(COUNTER, 7 + 8*d), 1, LEFT, "0")


def offset(v):
    """First pair ending tick inside a block, or 10 if absent."""
    if v % 4 != 3:
        raise ValueError("unarmed register")
    if v == 19:
        return 10
    if v == 3:
        return 6
    return 8 if v in (7, 11, 27) else 4


def diagnosis(value):
    """Optional writes after sampling the fifth return of the D=0 start."""
    if value is None:
        return []
    if value not in range(16):
        raise ValueError("expected DBAC in 0..15")
    return [(TRANSFER, HEAD + TRANSFER + ray)
            for ray, bit in zip(RAYS, f"{value ^ 8:04b}") if bit == "1"]


@dataclass(frozen=True)
class Trial:
    backend: str
    hit: int | None
    seal: int | None
    returns: tuple


def replay(d=0, *, edit=None, through=END, backend="auto"):
    if d and edit is not None:
        raise ValueError("the diagnostic starts from D=0")
    row = initial(d)
    changes = diagnosis(edit)
    used, hit = first(row, "00", through, backend, vertical=True, site=1, flips=changes)
    probes = [(t, 1, 33) for t in range(0, through + 1, 10)]
    probes.extend((t, HEAD + t, WIDTH) for t in range(0, through + 1, TICKS))
    probes.sort()
    _, rows = sample(row, probes, backend, flips=changes)
    ans, seal = None, None
    moving = 7 + 8*d
    returns = []
    for (t, i, _), raw in zip(probes, rows):
        if i == 1:
            x = int(raw[::-1], 2)
            if x % 2**31 == BLOCK and x >> 31 and seal is None:
                seal = t
            lag = offset(x % 32)
            if lag < 10 and t + lag <= through:
                if seal is not None:
                    raise AssertionError(("hit after seal", seal, t, lag))
                if ans is None:
                    ans = t + lag
        else:
            if raw != state(COUNTER, moving):
                raise AssertionError(("moving program", t, moving, raw))
            returns.append(moving)
            moving = step(COUNTER, edit if t == TRANSFER and edit is not None else moving)
    if hit != ans:
        raise AssertionError(("wrong alarm", hit, ans))
    return Trial(used, hit, seal, tuple(returns))


if __name__ == "__main__":
    for raw, change in [(1, None), (0, None), (0, 0), (0, 4), (0, 12)]:
        run = replay(raw, edit=change)
        tag = "ordinary" if change is None else f"diagnostic DBAC={change:04b}"
        print(f"{run.backend} D={raw} {tag}, first 00 {run.hit}, first seal {run.seal}")
