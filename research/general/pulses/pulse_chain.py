"""Compose raw controlled toggles, in spatial order, on one Rule 30 row."""
from dataclasses import dataclass

from research.general.pulses.pulses import run


@dataclass(frozen=True)
class Stage:
    target: int
    controls: tuple[int, ...]

    def apply(self, b):
        return self.target ^ (b and not any(self.controls))


def binary(mask, x):
    """The bit numbered 2*x+b of mask is the next running bit."""
    if mask not in range(16) or x not in (0, 1):
        raise ValueError("expected a four-bit table and a one-bit operand")
    target = mask >> (2*x) & 1
    when_set = mask >> (2*x + 1) & 1
    return Stage(target, (int(target == when_set),))


def layout(stages, initial, limit=1_000_000):
    """Concrete conservative schedule from the proof. The limit counts ticks."""
    if initial not in (0, 1) or limit < 0:
        raise ValueError("expected a bit and a nonnegative limit")
    row, site = 0, 0
    slots = []
    for stage in stages:
        if stage.target not in (0, 1) or any(c not in (0, 1) for c in stage.controls):
            raise ValueError("all operands must be bits")
        exponent = site + max(0, 2 * len(stage.controls) - 1)
        if exponent >= limit.bit_length() or site // 2 + (1 << exponent) > limit:
            raise ValueError("the uniform schedule exceeds the simulation limit")
        slots.append(site)
        row |= stage.target << site
        for i, c in enumerate(stage.controls):
            row |= c << (site + 2*i + 1)
        site += 2 << exponent
    return row | (initial << site), slots + [site]


def replay(stages, initial, limit=1_000_000):
    """Yield tick, physical position and value, in chronological order."""
    x, slots = layout(stages, initial, limit)
    t, v = 0, initial
    yield 0, slots[-1], v
    for i in reversed(range(len(stages))):
        target = slots[i]
        next_tick = (slots[-1] - target) // 2
        x = run(x, next_tick - t)
        result = x >> target & 1
        v = stages[i].apply(v)
        if v != result:
            raise AssertionError((next_tick, target, v, result))
        t = next_tick
        yield t, t + target, result


if __name__ == "__main__":
    # Stage list in spatial order, so the rightmost gate executes first.
    for event in replay([Stage(1, (0,)), Stage(0, (0,))], 1):
        print("tick={} site={} bit={}".format(*event))
