"""Independent finite checks for the Beat quiet-row obstruction (anchor 1)."""

from research.coupler.beat.coupler_beat import bit, prepare
from research.general.orbits.orbits import sample


def check(words, tail=None, backend="auto"):
    """Check a finite family that shares its entire eastern continuation.

    All words start at site 4 and have the same length. The last possible
    difference is at b = 3+length. Inspect every tick for a raw 00 at zero.
    Check the one-time test used in the proof as well.
    """
    words = tuple(words)
    if not words or not words[0] or len(words) != len(set(words)):
        raise ValueError("expected distinct nonempty words")
    width = len(words[0])
    if not all(len(w) == width for w in words):
        raise ValueError("all words must end at the same position")
    b = width+3
    tick = 5*(b-1)+27
    bound = 120*(b-1)+1152
    # All sites < 4-tick agree with the clock by locality.
    lo = 4-tick
    count = b+tick-lo+1
    ref = "".join(str(bit(i-1+10*tick)) for i in range(lo, lo+count))
    windows = [(s, 0, 1) for s in range(bound+1)]
    windows.insert(tick+1, (tick, lo, count))
    result = {}
    for w in words:
        used, lines = sample(prepare(w, tail), windows, backend)
        matches = lines.pop(tick+1) == ref
        first = "".join(lines).find("00")+1 or None
        if not matches and first is None:
            raise AssertionError((w, "missed mismatch at test tick"))
        if first and first % 8:
            raise AssertionError((w, first))
        result[w] = (matches, first)
    if sum(ok for ok, _ in result.values()) > 1:
        raise AssertionError("the test interval masked two different inputs")
    if sum(t is None for _, t in result.values()) > 1:
        raise AssertionError("two distinct rows failed to report")
    return used, result
