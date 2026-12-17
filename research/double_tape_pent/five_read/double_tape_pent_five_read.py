"""A time-independent vertical test for every label of the Pent station."""
from argparse import ArgumentParser

from research.double_relay.port.double_relay_port import PERIOD, intervention
from research.double_relay.port_alternate.double_relay_port_alternate import install
from research.general.orbits.orbits import sample

SITE = -500
LAG = 101
GUARD = 429
SPAN = 4872


def events(samples):
    """Emit (completion tick, label) using the last 4873 bits of this site only.

    A guard recognizes a mismatch with the bit 101 ticks ago, preceded
    by 429 matches. Find the most recent low among five earlier slots.
    No known phase, program, input, or spacing between reports is used.
    """
    ring = bytearray(SPAN+1)
    n = len(ring)
    matched = 0
    for t, bit in enumerate(samples):
        if bit not in ("0", "1"):
            raise ValueError("expected binary samples")
        ring[t % n] = bit == "1"
        if t < LAG:
            continue
        if ring[t % n] == ring[(t-LAG) % n]:
            matched += 1
            continue
        if matched >= GUARD and t >= SPAN:
            for q in range(5):
                pos = t-SPAN+(4-q)*LAG
                if not ring[pos % n]:
                    if ring[(pos+LAG) % n]:
                        yield t, q
                    break
        matched = 0


def column(row, ticks, *, flip=None, backend="auto"):
    """Measure a finite prefix of the real Rule 30 column, including tick zero."""
    if type(ticks) is not int or ticks <= 0:
        raise ValueError("expected positive duration")
    if flip is not None and not 0 <= flip[0] < ticks:
        raise ValueError("intervention outside the observed ticks")
    windows = ((t, SITE, 1) for t in range(ticks))
    return "".join(sample(row, windows, backend, flip=flip)[1])


def observe(part, *, edit=None, backend="auto"):
    """The optional diagnostic reverses -301 after a one-based packet write."""
    flip = None if edit is None else intervention(edit)
    return list(events(column(part.row, part.end, flip=flip, backend=backend)))


def heads(hits):
    """Interpret the five labels of the ordinary alternating relay."""
    return "".join("-0110"[q] for _, q in hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=11)
    args = parser.parse_args()
    if args.count < 6:
        parser.error("at least six passes are needed for these edits")
    part = install("00", "1", args.count)
    print("Site", SITE, "ticks 0 to", PERIOD*args.count-1)
    for edit in (None, 6, 5):
        hits = observe(part, edit=edit)
        print("Edit", intervention(edit) if edit else None)
        print("Heads", heads(hits), "empty events", [t for t, q in hits if q == 0])
