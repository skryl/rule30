"""Apex return with a single diagnostic edit in the generated message."""

from argparse import ArgumentParser

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, SITE, START, baseline, starts
from research.tag_relay_apex.overview.tag_relay_apex_land import ARRIVE, MESSAGES, controls, supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import shared
from research.tag_relay_apex.overview.tag_relay_apex_return import board, period, turn
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance

ALTERNATE = (5, 0, 0, 0, 5, 13, 11, 13, 13, 8, 8, 1, 0, 5, 0, 13)


def coordinate(k):
    """Message bit zero in a turn with k extra spins."""
    if k < 0:
        raise ValueError("negative spin count")
    return 16432 + 70*k, 109 + 7*k


def certificate(i):
    """Reproduce the complete six-bit suffix certificate in ApexFlipCheck."""
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    face, trace = controls()
    state = int(face[::-1], 2) | ((MESSAGES[i] ^ 1) << len(face))
    width, mask, path = len(face) + 38, (1 << 64)-1, 0
    for t, pair in enumerate(trace):
        if width < 2 or state & 3 != pair:
            raise AssertionError(("western boundary", i, t))
        keep, mask = advance(mask, state >> (width-2) & 3)
        path |= (keep + 8*mask) << (67*t)
        width += keep-2
        state ^= (state >> 1) | (state >> 2)
    j = ALTERNATE[i]
    if width < WIDTHS[j] or (state ^ PHASES[j]) & ((1 << WIDTHS[j])-1):
        raise AssertionError(("landing code", i))
    return width, path


def landing(i, future="", *, right="0", backend="auto"):
    """Replay both landings from one common received row."""
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    west = supply(future, backend)
    row = Row(west + word(MESSAGES[i], 38), -len(west), right=right)
    taps = []
    for change, j in ((None, ARRIVE[i]), ((0, 0), ALTERNATE[i])):
        point = (260, -109-len(future), len(future)+WIDTHS[j])
        engine, (data,) = sample(row, [point], backend, flip=change)
        if data != future + word(PHASES[j], WIDTHS[j]):
            raise AssertionError(("landing", i, change))
        packet = data[len(future):]
        taps.append((packet[9], packet[12]))
    if taps[0] == taps[1]:
        raise AssertionError(("indistinguishable landing", i))
    return engine, ARRIVE[i], ALTERNATE[i]


def replay(i, k=0, *, before=(), after=(), right="0", left="0", backend="auto"):
    """Compare two executions of one board differing at one message site.

    The continuation contains the 3967 shared western sites from Fixed.lower.
    These cover the full light cone of the final sampled sensor interval.
    """
    before, after = tuple(before), tuple(after)
    date, site = coordinate(k)
    row = board(i, before + (k,) + after, shared(backend),
                left=left, right=right, backend=backend)
    base = sum(map(period, before))
    entry = i
    for h in before:
        entry = turn(h, entry)
    outputs = []
    for change, j in ((None, ARRIVE[entry]), ((base + date, site), ALTERNATE[entry])):
        q = (j+k) % 16
        t = base + period(k)
        points = [(base + date, site, 38), (t, 0, WIDTHS[q])]
        labels = [q]
        for h in after:
            q = turn(h, q)
            t += period(h)
            points.append((t, 0, WIDTHS[q]))
            labels.append(q)
        points.append((t, -3967, 3967))
        points.extend((t + r, SITE, 1) for r in range(EVENT + 203))
        engine, data = sample(row, points, backend, flip=change)
        if data[0] != word(MESSAGES[entry], 38):
            raise AssertionError(("message", entry))
        for a, value in enumerate(labels, 1):
            if data[a] != word(PHASES[value], WIDTHS[value]):
                raise AssertionError(("return", a, value))
        if data[len(labels)+1] != shared(backend):
            raise AssertionError("different western continuation")
        trace = "".join(data[len(labels)+2:])
        changed = tuple(r for r, b in enumerate(trace) if int(b) != baseline(r))
        hits = starts(trace)
        if (changed, hits) != (((EVENT,), (START,)) if q == 5 else ((), ())):
            raise AssertionError(("sensor", q, changed, hits))
        outputs.append((tuple(labels), hits))
    return engine, outputs[0], outputs[1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--right", default="10110")
    args = parser.parse_args()
    for phase in range(16):
        width, _ = certificate(phase)
        test = replay if args.full else landing
        name, ordinary, edited = test(phase, right=args.right)
        print(f"{name}  {phase:2}  width {width:2}  {ordinary}  {edited}")
