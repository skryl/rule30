"""Recover two whole moving histories from one short ordinary trace."""

from research.double_relay_bobbin_track.solo_fence.double_relay_bobbin_track_solo_fence import SITE, control
from research.double_relay_bobbin_track.solo_fence_pair.double_relay_bobbin_track_solo_fence_pair import generated
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def record(row, tap, q, backend="auto"):
    """Look one ray west of the changing tap, starting at ordinary time 0."""
    if q < 2 or q % 2:
        raise ValueError("expected a positive even half-period")
    _, raw = sample(row, [(t, tap - 1 + t, 1) for t in range(2 * q + 1)], backend)
    return "".join(raw)


def decode(film):
    """Return a full cycle of both rays, using only the measured samples."""
    binary(film)
    q = (len(film) - 1) // 2
    if q < 2 or q % 2 or len(film) != 2 * q + 1:
        raise ValueError("expected 2q+1 bits for positive even q")
    change = [int(a != b) for a, b in zip(film, film[1:])]
    second = [a & b for a, b in zip(change[:q], change[q:])] * 2
    if all(second):
        raise ValueError("a constant high cannot flip the tap in even time")
    anchor = second.index(0)
    first = [0] * (2 * q)
    first[anchor] = change[anchor]
    # Sweep backward once, crossing the cyclic seam if necessary.
    for j in range(1, 2 * q):
        t = (anchor - j) % (2 * q)
        first[t] = (1 - first[(t + 1) % (2 * q)]) if second[t] else change[t]
    if any(a == b for a, b in zip(first[:q], first[q:])):
        raise ValueError("inconsistent tap phase")
    return tuple("".join(map(str, bits)) for bits in (first, second))


def expand(film, ticks):
    if ticks < 1:
        raise ValueError("expected a positive horizon")
    return tuple(int((bits[::-1] * ((ticks + len(bits) - 1) // len(bits)))[-ticks:], 2)
                 for bits in decode(film))


def circuit(film, depth, hops):
    if depth < 0 or hops < 5:
        raise ValueError("need a nonnegative depth and at least five hops")
    return control(depth + hops, hops, expand(film, depth + hops), announce=True)[:-1]


def example(word, west="", backend="auto"):
    """Generate every wire cell using a provisional west of the caller's choice."""
    queue, _, appointment, board = generated(word, announce=True)
    f = board.flights[0]
    tap = appointment.tap
    depth = SITE - tap
    east = board.row.data[tap - board.row.start:]
    provisional = Row(binary(west) + east, tap - len(west))
    q = 1 << (3 * appointment.rank + 1)
    film = record(provisional, tap, q, backend)
    encoded = circuit(film, depth, f.hops)
    actual = "".join(str(board.row[tap - 1 - j]) for j in range(2 * f.hops))
    if encoded != actual or expand(film, f.tick) != f.pins:
        raise AssertionError("reconstruction failed")
    return queue, film, appointment.tick, f.tick, len(encoded)


if __name__ == "__main__":
    for w in ("1", "10"):
        current, tape, full, early, size = example(w)
        print(w, current, len(tape), full, early, size)
