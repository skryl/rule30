"""Replay the finite rectangles separating phases of the Bell pilot."""

import argparse
from itertools import product

from research.compass_bell.overview.compass_bell import Target, encode_program, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.transit.stride.transit_stride import times
from research.watch_head.pilot.watch_head_pilot import BASE, P


def observations(rows, k, width, backend):
    """All 104 strobe representatives, using one unedited master orbit."""
    slots = times(k)
    left = -k-(rows-1)
    lo = 1+slots.start
    stop = P*103+1+slots.stop
    device, raw = sample(BASE, [(t, t+left, width+rows-1)
                                for t in range(lo, stop+rows-1)], backend)
    # A movie keeps the same spatial coordinates as time advances.
    lookup, pictures = {}, []
    for i in range(stop-lo):
        image = tuple(raw[i+j][rows-1-j:rows-1-j+width] for j in range(rows))
        pictures.append(lookup.setdefault(image, len(lookup)))
    groups = {}
    labels = []
    for s in range(104):
        images = frozenset(pictures[P*s:P*s+len(slots)])
        if len(images) != len(slots):
            raise AssertionError(("repeated movie", s, rows))
        labels.append(groups.setdefault(images, len(groups)))
    return device, labels


def key(p, z, word):
    if not word:
        return 0, z % 4
    label = ((10, 1), (4, 3))[p.armed(0)][int(word[0])]
    extra = int(not p.armed(1))+int(word[1] == "0") if len(word) >= 2 else 0
    return label, extra


def classes(six, seven):
    """Use the proved period reduction for additional encoded examples."""
    groups = {}, {}
    for size in range(1, 5):
        for mark in range(size):
            p = Target(Program(("1",)+("",)*(size-1)), mark)
            for z in (0, 1, 2, 3, encode_program(p)):
                for length in range(5):
                    for bits in product("01", repeat=length):
                        word = "".join(bits)
                        s = launch(p, z, 0, word) % 104
                        label, extra = key(p, z, word)
                        for g, k, value in zip(groups, (label, (label, extra)),
                                               (six[s], seven[s]), strict=True):
                            if g.setdefault(k, value) != value:
                                raise AssertionError((p, z, word))
    counts = tuple(len(set(g.values())) for g in groups)
    if counts != (5, 16) or any(len(g) != n for g, n in zip(groups, counts, strict=True)):
        raise AssertionError(counts)
    return counts


def replay(backend="auto"):
    name, (start, again) = sample(BASE, [(0, -17, 167), (3328, 3328-17, 167)], backend)
    if start != again:
        raise AssertionError("pilot failed to return")
    a, six = observations(6, 4, 16, backend)
    b, seven = observations(7, 10, 22, backend)
    if a != name or b != name or six != list(range(26))*4 or seven != list(range(104)):
        raise AssertionError("unexpected partition")
    return name, classes(six, seven)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    used, counts = replay(parser.parse_args().backend)
    print(used, "strobe classes 26 104, Bell classes", *counts)
