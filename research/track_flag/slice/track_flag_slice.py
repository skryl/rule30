"""Cold finite test of a consecutive suffix on the Cluster path.

The clock selects the path and suffix length. Only the raw bits, in time
order, are passed to the fixed interpreter's reader.
"""

from research.track_flag.cluster.track_flag_cluster import logs
from research.track_flag.slate.track_flag_slate import Reader


def test(program, bits):
    """Start cold and return only the final transition's report."""
    reader = Reader(program)
    report = False
    for bit in bits:
        report = reader.read(bit)
    return report


def answer(program, m, t, observe, r=0):
    """Query at absolute tick t using the raw path samples since join tick r.

    observe(i) gives the archived cell at absolute tick i. The caller can
    discard everything before t+1-logs(m+1, t) for this query.
    """
    if min(m, t, r) < 0:
        raise ValueError("negative query argument")
    if t < r+logs(m+1, r):
        return False
    n = logs(m+1, t)
    return test(program, (observe(i) for i in range(t+1-n, t+1)))
