"""Where the stationary receiver differs from a continuing courier.

All preparations here are finite. One extra courier block supplies the exact
homogeneous-control suffix needed for the comparison, by Seam.steady.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.post_resume.double_relay_bobbin_track_post_resume import fixture
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_chime.courier.track_chime_courier import period, prepare


def discrepancy(shorter, longer):
    """Signed location of the rightmost mismatch, with seam at zero."""
    return next((-i for i, (a, b) in enumerate(
        zip(reversed(shorter), reversed(longer)), 1) if a != b), None)


@dataclass(frozen=True)
class Front:
    hops: int
    site: int
    bits: str
    reached: str
    received: str


def probe(hops, backend="auto"):
    """Follow the rightmost difference to the end of the courier."""
    if hops < 0:
        raise ValueError("nonnegative hop count required")
    a = prepare(hops, 0, backend)
    b = prepare(hops+1, 0, backend)
    tick = period(0)*hops
    site = discrepancy(a, b)
    if site is None or not -20002 <= site+tick+hops < 0:
        raise AssertionError("missed the bounded seam")
    # Only the western part of each cone needs control. Both apertures are 01100.
    windows = [(tick, site+tick, 1), (tick+18958, -1044-hops, 1)]
    traces = [sample(Row(w+"01100", -len(w)), windows, backend)[1] for w in (a, b)]
    record = Front(hops, site, a[site]+b[site],
                   traces[0][0]+traces[1][0], traces[0][1]+traces[1][1])
    if record.reached[0] == record.reached[1] or record.received != "10":
        raise AssertionError(record)
    return record


@dataclass(frozen=True)
class Launch:
    date: int
    source: int
    site: int
    aperture: str
    bits: str


def edit(appendant="101", backend="auto"):
    """One raw initial toggle reproduces the continuing suffix at launch."""
    a, b = (prepare(i, 0, backend) for i in (1, 2))
    p, x = fixture(appendant, a)
    _, y = fixture(appendant, b)
    t = p.tick+1
    site = 161+discrepancy(a, b)
    source = 1+discrepancy(x.data, y.data)
    if source != site-t or x.start+len(x.data) != 1 or y.start+len(y.data) != 1:
        raise AssertionError("preload position")
    windows = [(s, j, 1) for s, j, _ in p.prior]+[(t, site, 166-site)]
    ordinary, longer = [sample(x0, windows, backend)[1] for x0 in (x, y)]
    changed = sample(x, windows, backend, flip=(0, source))[1]
    if (ordinary[:-1] != changed[:-1] or changed != longer
            or ordinary[-1][1:] != changed[-1][1:] or ordinary[-1][0] == changed[-1][0]):
        raise AssertionError("one-site test")
    if ordinary[-1][:-5] != a[site-161:] or longer[-1][:-5] != b[site-161:]:
        raise AssertionError("wrong western supply")
    return Launch(t, source, site, ordinary[-1][-5:], ordinary[-1][0]+changed[-1][0])


if __name__ == "__main__":
    for count in range(3):
        print(probe(count))
    print(edit())
