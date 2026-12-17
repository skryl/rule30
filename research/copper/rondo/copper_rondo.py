"""Three consecutive highs suffice on the fixed Script timing residues."""
from itertools import pairwise


def listen(dates, *, launch=False):
    """Return the high index where each detected singleton half-cycle starts."""
    seen = False
    for k, (u, v) in enumerate(pairwise(dates)):
        if v <= u:
            raise ValueError("high pulse dates must increase")
        gap = v-u
        if seen and gap % 35 == (32 if launch else 3):
            yield k-1
        seen = gap % 35 == 3 if launch else gap % 7 == 4
