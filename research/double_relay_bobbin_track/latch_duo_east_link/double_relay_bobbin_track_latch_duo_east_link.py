"""Opposite receiver windows on a small, directly evolved single-cell row."""
from research.compass.tally.compass_tally import evolve
from research.double_relay_bobbin_track.latch_duo_east_wire.double_relay_bobbin_track_latch_duo_east_wire import Wire


def multiplier(width):
    """The product with 2**(width+1) is one modulo seven."""
    if width < 0:
        raise ValueError("negative width")
    return 1 << (2-width % 3)


def jump_mod(unit, width, modulus):
    """Delay from ordinary to complementary window, as a residue."""
    m = multiplier(width)
    return (unit*(4*m*pow(2, width, modulus)-2)) % modulus


def contacts(bit, copies=2, *, when=None):
    """Issue the same ray on a pair of unit-clock appointments.

    Use the one-cell seed. Its third ray toggles every two ticks from
    tick one. The witness tracks the two columns at an ordinary and a
    complementary window. No Queue encoding is assumed in this example.
    """
    if bit not in (0, 1) or copies < 1:
        raise ValueError("need a bit and a positive copy count")
    w = Wire(1, 9+2*bit, 0)
    if when is not None and not 0 <= when <= w.tick:
        raise ValueError("edit must be on the earlier ray")
    scale = 1 << w.width
    t = w.tick+28*w.base.mod(scale)
    jump = 4*scale*multiplier(w.width)-2
    current = 0
    x = 1 << w.width
    if when is not None:
        current = when
        x = evolve(x, current) ^ (1 << (w.width-3))
    for _ in range(copies):
        for u in (t, t+jump):
            x = evolve(x, u-current)
            current = u
            tap = (x >> (w.width-3)) & 1
            pair = []
            for j in range(4):
                pair.append((x >> (w.width-w.lag-1-j)) & 3)
                current += 1
                x = evolve(x, 1)
            yield u, tap, tuple(pair)
        t += 28*scale


if __name__ == "__main__":
    for b in (0, 1):
        for edit in (None, 9+2*b):
            print(b, edit, list(contacts(b, when=edit)))
