"""Recover the first-pair residue from two raw readings every 25 ticks."""
from dataclasses import dataclass

from research.compass_queue.flare_retry.compass_queue_flare_retry import encode
from research.double_relay_bobbin_track.post_flash.double_relay_bobbin_track_post_flash import alarm
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Readout:
    wake: int | None
    writes: tuple
    result: int | None


def update(phase, data, a, b):
    """One stop. Each sample is 0 or 1. Only 13 clock phases matter."""
    return (phase + 25) % 13, data if a or b else phase


def site(u):
    """Position u ticks into the walk."""
    m, s = divmod(u, 25)
    return 2 - 13 * m - max(0, s - 12)


def replay(row, cut, patience, stops, *, flip=None, backend="auto", initial=None):
    """Try a bounded observation, with optional one-site intervention.

    Patience and stops truncate the replay. Neither enters the transducer.
    No wake in this finite window by itself says nothing about later ticks.
    """
    if min(cut, patience, stops) < 0:
        raise ValueError("negative time or stop count")
    if flip and flip[0] >= cut:
        raise ValueError("start the receiver after the edit")
    windows = [(t, -5, 8) for t in range(cut, cut + patience + 1)]
    _, data = sample(row, windows, backend, flip=flip)
    wake = next((t for (t, _, _), w in zip(windows, data, strict=True)
                 if alarm(*(int(w[i]) for i in (0, 1, 3, 7)))), None)
    if wake is None or not stops:
        return Readout(wake, (), initial)
    probes = [(wake + u, site(u), 1)
              for j in range(stops) for u in (25 * j, 25 * j + 1)]
    _, data = sample(row, probes, backend, flip=flip)
    phase, value = wake % 13, initial
    writes = []
    for m, (a, b) in enumerate(zip(data[::2], data[1::2], strict=True)):
        phase, value = update(phase, value, int(a), int(b))
        if a == b == "0":
            writes.append((m, value))
    return Readout(wake, tuple(writes), value)


if __name__ == "__main__":
    for w, cut in (("00", 500), ("10", 500), ("11", 500), ("01", 5000)):
        r = replay(encode(0, w), cut, 500, 1000)
        print(w, "wake", r.wake, "writes", len(r.writes),
              "last", r.writes[-1:] or None)
