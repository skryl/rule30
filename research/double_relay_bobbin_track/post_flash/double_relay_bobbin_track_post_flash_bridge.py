"""Run the four-cell detector on the two physical Bridge experiments."""

from research.double_relay_bobbin_track.post_flash.double_relay_bobbin_track_post_flash import observed
from research.general.orbits.orbits import sample
from research.penta.bridge.penta_bridge import CONTACT, PHASE, THROUGH, row


def check(raw, flip=False, *, backend="auto", full=False):
    """Scan actual simultaneous windows, optionally from tick zero."""
    lo = 0 if full else THROUGH - 64
    end = THROUGH + 512
    windows = [(t, -5, 8) for t in range(lo, end + 1)]
    name, data = sample(row(raw), windows, backend, flip=CONTACT if flip else None)
    active = (raw == "10") ^ flip
    events = [t for t, w in enumerate(data, lo) if observed(int(w[::-1], 2))]
    if active:
        assert events[0] == THROUGH
        for cut in range(THROUGH, end + 1):
            limit = cut + (cut - THROUGH + 158) // 2
            if limit <= end:
                assert any(cut <= t <= limit for t in events)
    else:
        assert not events
    return name, events


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true", help="begin scanning at tick 0")
    args = p.parse_args()
    for raw in PHASE:
        for edited in (False, True):
            engine, events = check(raw, edited, full=args.full)
            print(engine, raw, "flip" if edited else "normal", len(events), events[:4], flush=True)
