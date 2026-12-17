"""A recurrent four-site socket with a live fifth bit in Rule 30."""

from argparse import ArgumentParser

from research.double_relay_bobbin_track.post_flash_twin.double_relay_bobbin_track_post_flash_twin import CONTACT, FIRST, bridge
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PHASES = (131, 26, 37, 10)
GUARDS = ("0110", "1110", "1100", "1110")
TICKS = (1, 4, 3, 18)
WEST = (1, 2, 1, 9)
OFFSETS = (17, 18, 22, 25)


def initial(slot, b, east="0"):
    """The active bit starts at site zero. No guard to its right."""
    left = "".join(str(bit(PHASES[slot] - 1 - i)) for i in range(143))
    return Row(GUARDS[slot] + str(int(bool(b))), -4, left, east)


def paths(slot, b):
    """All compatible eight-cell blocks through one transfer."""
    p = PHASES[slot] - 1
    lo = bit(p) + 2 * int(GUARDS[slot][::-1], 2) + 32 * int(bool(b))
    states = set(range(lo, 256, 64))
    output = [sorted(states)]
    for u in range(TICKS[slot]):
        move = (u + OFFSETS[slot]) % 2
        assert move or bit(p - 1) or all(z & 1 == bit(p) for z in states)
        west = bit(p - 2) + 2 * bit(p - 1)
        states = {(step(west + 4 * z + (ext << 10)) >> (1 - move)) % 256
                  for z in states for ext in (0, 1)}
        output.append(sorted(states))
        p += 39 - move
    k = (slot + 1) % 4
    value = b ^ (slot != 2)
    assert p % 143 == PHASES[k] - 1
    assert {z % 64 for z in states} == {bit(p) + 2 * int(GUARDS[k][::-1], 2) + 32 * value}
    return output


def check(row, t, j, slot, b, steps, *, times=(), flips=(), backend="auto"):
    """Compare all five raw cells at each handoff, including multiple edits.

    The optional times are *handoff indices*. A change inverts the incoming
    bit after sampling, leaving all cells to its west untouched.
    """
    if not steps or any(s < 0 or s >= steps for s in times):
        raise ValueError("bad step count or edit index")
    windows = []
    expected = []
    changes = list(flips)
    for u in range(steps):
        windows.append((t, j - 4, 5))
        expected.append(GUARDS[slot] + str(b))
        if u in times:
            changes.append((t, j))
            b ^= 1
        b ^= slot != 2
        t += TICKS[slot]
        j -= WEST[slot]
        slot = (slot + 1) % 4
    name, data = sample(row, windows, backend, flips=changes)
    if data != expected:
        i = next(i for i, w in enumerate(data) if w != expected[i])
        raise AssertionError((windows[i], data[i], expected[i]))
    return name, data


def generated(word, edited, *, rewrite=None, rounds=32, backend="auto"):
    """Optionally flip the generated head and a later physical slot D."""
    times = [] if rewrite is None else [4 * rewrite + 3]
    return check(bridge(word), FIRST + 1, 6, 0, int(word[1]) ^ edited, 4 * rounds,
                 times=times, flips=[CONTACT] if edited else [], backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for k in range(4):
        for b in (0, 1):
            paths(k, b)
            _, raw = check(initial(k, b), 0, 0, k, b, 128, backend=args.backend)
            print(k, b, *raw[:5])
    if args.full:
        for word in ("10", "01"):
            for edited in (False, True):
                for m in (None, 7):
                    mode, raw = generated(word, edited, rewrite=m, backend=args.backend)
                    print(mode, word, "flip" if edited else "normal",
                          "rewrite", m, "A data", "".join(x[-1] for x in raw[::4]), flush=True)
