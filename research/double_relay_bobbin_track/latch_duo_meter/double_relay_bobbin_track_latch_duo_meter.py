"""Resume listening at any tick, reading exactly one raw site per tick."""
from collections.abc import Iterable

from research.double_relay_bobbin_track.latch_duo_twin.double_relay_bobbin_track_latch_duo_twin import anchor, prepare
from research.general.orbits.orbits import sample


PHASES = (6, 19, 9, 4, 18, 25, 28, 14, 23, 27, 13)


def sync(bits: Iterable[int]) -> int:
    seq = tuple(bits)
    if len(seq) != 5 or any(x not in (0, 1) for x in seq):
        raise ValueError("need five initial bits")
    key = sum(x << j for j, x in enumerate(seq))
    return PHASES.index(key) if key in PHASES else 0


def probe(q):
    return 7 if (1830 >> (q % 11)) & 1 else 6


def expected(q):
    return int(q % 11 not in (3, 6))


def reports(row, start, count, *, flip=None, backend="auto"):
    """Absolute mismatch dates during count ticks after five samples at site 7.

    The start time is only used to address the replay. No timestamp
    or information about the gate enters the detector.
    """
    if min(start, count) < 0:
        raise ValueError("need nonnegative start and count")
    _, key = sample(row, [(start+k, 7, 1) for k in range(5)], backend, flip=flip)
    phase = sync(map(int, key))
    if not count:
        return []
    windows = [(start+5+k, probe(phase+5+k), 1) for k in range(count)]
    _, raw = sample(row, windows, backend, flip=flip)
    return [start+5+k for k, x in enumerate(raw) if int(x) != expected(phase+5+k)]


if __name__ == "__main__":
    for z in (0x451451450, 0x114514515):
        for edit in (None, (6, anchor(4)+8)):
            for start in (0, 2500, 5001):
                dates = reports(prepare(z), start, 1800, flip=edit)
                print(hex(z), edit, start, len(dates), dates[:4])
