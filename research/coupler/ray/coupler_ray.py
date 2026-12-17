"""Outer edge of the light cone at a late Canal first report."""
from research.coupler.causal.coupler_projection import predecessors
from research.coupler.wake.coupler_wake import seed
from research.general.orbits.orbits import sample


def ray_counts():
    """Require ten zero centers on a diagonal, then three prior quiet ticks."""
    words = {0}
    counts = [1]
    for width in range(2, 14):
        words = {y for x in words for y in predecessors(x, (11-width) % 13, width-1)
                 if width > 10 or y < 1 << (width-1)}
        counts.append(len(words))
    return counts


def trace(word, backend="auto", *, edit=False):
    """Sample before the optional single intervention at tick 30."""
    requests = [(t, 0, 11) for t in range(131)]
    mode, rows = sample(seed(word), requests, backend, flip=(30, 10) if edit else None)
    first = next((t for t, w in enumerate(rows) if w[:2] == "01"), None)
    path = ("0" if edit else rows[30][10]) + "".join(
        rows[30+i][10-i] for i in range(1, 10))
    return mode, first, path


if __name__ == "__main__":
    print("backward counts", *ray_counts())
    print("ordinary", *trace(0x25b6))
    print("control", *trace(0x25f6))
    print("diagnostic", *trace(0x25b6, edit=True))
