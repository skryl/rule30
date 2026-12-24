"""Straight, equally spaced command tests on one Rule 30 orbit.

A table-independent patch replaces the first i frames of a fixed periodic
exterior. The lanes have neither a trigger nor a first-hit convention.
"""

from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced import (
    beat, block, install as periodic, plus, program, tap,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced_switch import wire
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_joint import data
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=4)
def filler(g):
    if g < 2:
        raise ValueError("expected width at least two")
    stock = program(g, ((0, 0),))
    return "".join(block(d, True) for d in reversed(stock))


def patch(g, i):
    """No dimension, program or residue is used here."""
    if i < 0:
        raise ValueError("negative address")
    return filler(g)*i + data((g+2)*i, 8*g*i), 408-181116*g*i


def install(g, lines, i):
    bits, site = patch(g, i)
    west = periodic(g, lines, 0).left
    # Row indexes the left period relative to site. The absolute phase
    # of the exterior must be the same for all inputs.
    offset = (408-site) % len(west)
    return Row(bits, site, west[offset:]+west[:offset])


def rail(g, k):
    if g < 2 or k < 0:
        raise ValueError("invalid width or index")
    return beat(g, k, (g+2)*k)


def port(g, k, a):
    return plus(rail(g, k), wire(g, a))


def lows(g, lanes, frames, read):
    """List all events in a rectangle, including all overshoot dates."""
    return [(k, a) for k in range(frames) for a in lanes if not read(tap(port(g, k, a)))]


def replay(g, lines, i, frames, *, backend="auto"):
    if frames <= i:
        raise ValueError("sample rectangle ends too early")
    lanes = (None,) + tuple(range(g))
    windows = [tap(port(g, k, a)) for k in range(frames) for a in lanes]
    engine, bits = sample(install(g, lines, i), windows, backend)
    raw = {p: int(bit) for p, bit in zip(windows, bits)}
    events = lows(g, lanes, frames, raw.pop)
    row = lines[i % len(lines)]
    expected = [(i, None if row is None else row[0])]
    if raw or events != expected:
        raise ValueError((events, expected))
    return engine, events


if __name__ == "__main__":
    for args in [(2, (None, (0, 0)), i, 4) for i in range(3)] + [
        (3, ((1, 0), None), 1, 3),
        (3, ((1, 0), (1, 1)), 1, 3),
    ]:
        print(args, replay(*args), flush=True)
