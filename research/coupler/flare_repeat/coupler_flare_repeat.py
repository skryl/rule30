"""Two appearances of a fixed column word on the 27-cell installation."""
from dataclasses import dataclass

from research.compass_queue.flare_retry.compass_queue_flare_retry import tap
from research.coupler.flare_mark.coupler_flare_mark import board, launches, patch
from research.general.orbits.orbits import sample


WORD = "1011101010001"
LENGTH = 16725
FIRST = (170, 198)
LOSS = (1230, 19)
SECOND = (2878, 2899)


def dates(stream):
    """Return all starts in increasing order, including overlapping words."""
    return tuple(t for t in range(len(stream)-len(WORD)+1) if stream.startswith(WORD, t))


@dataclass(frozen=True)
class Trial:
    backend: str
    starts: tuple
    data: str
    second: str


def replay(edits=(), backend="auto"):
    """Read the column independently from the two moving tap groups."""
    if launches(1, 3)[-1] != (2878, "100110"):
        raise AssertionError("wrong second write")
    x = board(1)
    pins = [x.start+2878+tap(patch(1), j) for j in range(6, 10)]
    if pins != [2899, 2895, 2894, 2891]:
        raise AssertionError("incorrect moving taps")
    col = [(t, 2, 1) for t in range(LENGTH)]
    wire = [(2878, i, 1) for i in pins]
    contact = (1230, 19, 1)
    queries = sorted(col+wire+[contact])
    mode, out = sample(x, queries, backend, flips=sorted(edits))
    values = dict(zip(queries, out, strict=True))
    # The native API reports each tick immediately before a same-tick edit.
    for t, i in edits:
        if (t, i, 1) in values:
            values[t, i, 1] = str(1-int(values[t, i, 1]))
    return Trial(mode, dates("".join(values[q] for q in col)), values[contact],
                 "".join(values[q] for q in wire))


if __name__ == "__main__":
    for changes in ((), (LOSS,), (FIRST,), (SECOND,), (LOSS, SECOND)):
        print(changes, replay(changes))
