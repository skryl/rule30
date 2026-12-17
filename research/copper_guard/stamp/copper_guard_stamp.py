"""A fixed two-site record locating an unknown phase-two Wicket."""

from dataclasses import dataclass

from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Fix:
    distance: int
    wait: int
    high: bool

    @property
    def hit(self):
        return self.wait == 0 and not self.high


def frames(trits, width):
    """Slide one test along all complete windows. No site, phase or time input."""
    if width < 3 or any(v not in (0, 1, 2) for v in trits):
        raise ValueError("expected width at least three and ternary samples")
    east = sum((v == 2) << t for t, v in enumerate(trits))
    west = sum((v == 1) << t for t, v in enumerate(trits)) | (east & ~(east >> 1))
    columns = [east, west]
    for _ in range(width + 8):
        a, b = columns[-2:]
        columns.append((b >> 1) ^ (a | b))
    matches = []
    for d in range(width, 2, -1):
        possible = (1 << len(trits)) - 1
        for j in range(10):
            col = columns[d+j]
            possible &= col if (70 >> j) & 1 else ~col
        matches.append((d, possible))
    for t in range(len(trits) - width - 19):
        for d, mask in matches:
            where = (mask >> t) & 2047
            if where:
                u = (where & -where).bit_length() - 1
                yield Fix(d, u, bool((columns[d-3] >> (t+u)) & 1))
                break
        else:
            yield None


def record(row, site, steps, backend="auto", flip=None):
    """The runner applies a diagnostic flip after sampling the affected tick."""
    used, pairs = sample(row, [(t, site-1, 2) for t in range(steps)], backend, flip=flip)
    if flip is not None and flip[1] in (site-1, site):
        k, i = flip
        j = i - (site-1)
        v = pairs[k]
        pairs[k] = v[:j] + str(1-int(v[j])) + v[j+1:]
    return used, [2 if b == "1" else int(a) for a, b in pairs]


def replay(row, site, width, through, backend="auto"):
    """Compare every eligible start with direct low-site samples on a second run."""
    a = row.start
    if not 3 <= site-a <= width or through < 0:
        raise ValueError("out of range")
    steps = through + width + 20
    used, raw = record(row, site, steps, backend)
    _, levels = sample(row, [(11*j, a+3, 1) for j in range((through+10)//11+1)], backend)
    for t, got in enumerate(frames(raw, width)):
        j = (t+10)//11
        want = Fix(site-a, 11*j-t, levels[j] == "1")
        if got != want:
            raise AssertionError((t, got, want))
        if want.hit:
            _, trial = record(row, site, t+width+20, backend, (t, a+3))
            if next(frames(trial[t:], width)) != Fix(site-a, 0, True):
                raise AssertionError("fresh veto window still reported")
            return used, t, t+width+19
    return used, None, None


if __name__ == "__main__":
    for word, n in ((0, 0), (7, 1), (4375, 0)):
        print(word, replay(mounted(f"{word:b}"[::-1], n), 40, 26, 2200))
