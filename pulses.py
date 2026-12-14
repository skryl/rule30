"""Sparse conditional toggles on one Rule 30 orbit, using packed Python ints.

Bit j represents physical site j+t at tick t. No wrapping. Each step updates
the complete right half of this moving frame, which only depends on itself.
The first checkpoint is a return time of the original register. Each later
gap is a return time of every earlier seed, including its physical pulses.
"""
from itertools import product


def tick(frame):
    return frame ^ ((frame >> 1) | (frame >> 2))


def run(frame, steps):
    for _ in range(steps):
        frame = tick(frame)
    return frame


def seed(controls, target, commands, times):
    """Raw controls at 1, 3, 5, ... with zero spacers and target at 0."""
    if len(commands) != len(times):
        raise ValueError("one time for every command required")
    if any(t <= 0 or 2 * t <= 2 * len(controls) - 1 for t in times):
        raise ValueError("command overlaps data")
    if any(a >= b for a, b in zip(times, times[1:])):
        raise ValueError("times must increase")
    result = int(target)
    for i, c in enumerate(controls):
        result |= int(c) << (2 * i + 1)
    for t, p in zip(times, commands):
        result |= int(p) << (2 * t)
    return result


def bank(size):
    return product((0, 1), repeat=size)


def short_schedule(k, length, limit=1_000_000):
    """Exhaustively find common return times for all shorter raw seeds.

    Unlike the uniform Lean bound, which grows as a power tower, finding
    shorter gaps makes several small multi-command examples practical.
    This is an exponential enumerator with a tick cap for demonstrations.
    """
    if k < 0 or length < 0:
        raise ValueError("negative size")
    times = []
    states = [seed(c, b, (), ()) for c in bank(k) for b in (0, 1)]
    for i in range(length):
        gap = 1
        for start in states:
            curr = start
            for t in range(1, limit + 1):
                curr = tick(curr)
                if curr == start:
                    if t & (t - 1):
                        raise AssertionError("unexpected non-dyadic return")
                    gap = max(gap, t)
                    break
            else:
                raise ValueError("no common return within the tick cap")
        if not i:
            while gap < k:
                gap *= 2
        time = (times[-1] if i else 0) + gap
        if time > limit:
            raise ValueError("checkpoint exceeds tick cap")
        times.append(time)
        states += [x | (1 << (2 * time)) for x in states]
    return tuple(times)


def observe(controls, target, commands, times):
    """Check every target and pre-fire recall cell along the same orbit."""
    x = seed(controls, target, commands, times)
    low_mask = (1 << max(1, 2 * len(controls))) - 1
    step = 0
    results = []
    for t, p in zip(times, commands):
        prior = t - times[0]
        if prior < step:
            raise ValueError("overlapping demonstration windows")
        x = run(x, prior - step)
        if x & low_mask != seed(controls, target, (), ()):
            raise AssertionError("raw inputs did not return")
        x = run(x, times[0])
        results.append(x & 1)
        step = t
    return tuple(results)


def check(k, length, times=None):
    """Exhaustively compare actual evolution to the conditional XOR rule."""
    if times is None:
        times = short_schedule(k, length)
    results = 0
    for c in bank(k):
        for b in (0, 1):
            for p in bank(length):
                v = b
                expected = []
                for command in p:
                    v ^= command and not any(c)
                    expected.append(v)
                if observe(c, b, p, times) != tuple(expected):
                    raise AssertionError((c, b, p, expected))
                results += 1
    return times, results


if __name__ == "__main__":
    for inputs, pulses in [(0, 3), (1, 3), (2, 2), (3, 2), (4, 1), (8, 1)]:
        schedule, count = check(inputs, pulses)
        print(f"{inputs} controls, {pulses} pulses at {schedule}, {count} cases OK")
