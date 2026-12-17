"""Recover a shot from the retained suffix of a fixed two-site recording."""

from research.double_relay_bobbin_track.locator.double_relay_bobbin_track_locator import choices, record


def discard(tick):
    if tick < 0:
        raise ValueError("negative recording index")
    return (tick-max(0, tick.bit_length()-1))//2


def least(core, pairs):
    """Select the least advance rather than waiting for unanimity."""
    return min(choices(core, pairs), default=None)


def recent(core, pairs):
    """Return advance and start of the retained part, if recognized."""
    return least(core, pairs[discard(len(pairs)-1):])


if __name__ == "__main__":
    for advance, start in ((1, 3), (2, 2), (3, 4)):
        horizon = 2**(2*advance+start+1)
        data = record("101", advance, start, horizon)
        d = discard(horizon)
        result = recent("101", data)
        if result != (advance, start+d):
            raise AssertionError(result)
        print(len(data), "pairs", len(data)-d, "retained", result)
