"""Listen for announced one-site replies in raw Rule 30 orbits."""
from research.double_relay_bobbin_track.solo_fence.double_relay_bobbin_track_solo_fence import SITE
from research.double_relay_bobbin_track.solo_fence_pair import double_relay_bobbin_track_solo_fence_pair as pair
from research.general.orbits.orbits import sample


def assemble(east, stages, prefix=""):
    stages = tuple(stages)
    if any(k < 5 for _, k in stages):
        raise ValueError("the announcement uses at least five hops")
    return pair.assemble(east, stages, prefix, announce=True)


def listen(column, start=0):
    """Return (answer time, decoded bit) without any launch information."""
    if start < 0:
        raise ValueError("negative start")
    return tuple((t + 5, 1 - int(column[t + 5]))
                 for t in range(start, len(column) - 5)
                 if column[t:t + 5] in ("01100", "11100", "01000"))


def replay(board, flip=None, backend="auto"):
    """Verify all announcements through the answer to the edited launch."""
    if flip is not None and flip not in range(len(board.flights)):
        raise ValueError("unknown launch")
    flights = board.flights if flip is None else board.flights[:flip + 1]
    end = board.through if flip is None else flights[-1].receipt
    probes = [(t, SITE, 1) for t in range(end + 1)]
    probes.extend((f.tick, f.site, 2) for f in flights)
    edit = None if flip is None else (flights[-1].tick, flights[-1].site)
    _, raw = sample(board.row, sorted(probes), backend, flip=edit)
    column = "".join(v for v in raw if len(v) == 1)
    launches = [int(v[0]) for v in raw if len(v) == 2]
    expected = tuple((f.receipt, launches[i] ^ (i == flip))
                     for i, f in enumerate(flights))
    if listen(column, board.start) != expected:
        raise AssertionError("incorrect or missing announcement")
    return column, expected


if __name__ == "__main__":
    for word in ("1", "10"):
        q, _, _, b = pair.generated(word, announce=True)
        for edit in (None, 0):
            col, ((receipt, bit),) = replay(b, edit)
            print(word, q, edit, receipt, col[receipt - 5:receipt + 1], bit)
