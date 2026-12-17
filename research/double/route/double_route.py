"""Physical two-counter comparisons with a subsequent data write."""
import argparse

from research.double.counter.double_counter import State, install
from research.double.port.double_port import sweep
from research.general.orbits.orbits import sample

# Row index W, column index D. The same four masks serve all input dates.
MASKS = ((43643, 15632), (14226, 45525))
DETECTOR = f"{0xdaaaaaaaaaaaaaaa:065b}"[::-1]


def alarm_time(i, j, w, d, *, flip=False):
    """The unique firing time or None. Flip means site 71 at report +65."""
    if min(i, j) < 0:
        raise ValueError("the detector replay needs nonnegative inputs")
    t = 2048*min(i, j)
    if flip:
        return t+137 if i < j and w and not d else None
    if i < j and d:
        return t+(188 if w else 146)
    if j < i and w:
        return t+(169 if d else 133)
    return None


def source(i, j, w, d):
    """Zero dates 32*i and 32*j, with independent bits W and D."""
    return State(13, 30*i, 16*j, MASKS[w][d])


def xor_source(i, j, w):
    return State(2, 30*i, 16*j, 25190+w)


def first_word(s, backend="auto"):
    """The 236 cells from the marker to the last one, on the actual orbit."""
    t = 64*min(s.events())
    if t < 0:
        raise ValueError("the first report predates this row")
    _, (bits,) = sample(install(s, backend), [(t, 0, 236)], backend)
    if not bits.startswith("111001010") or bits[-1] != "1":
        raise AssertionError("missing first marker or right edge")
    return int(bits[::-1], 2)


def read(word, windows, edits=()):
    """Read (tick, site) pairs after the first report, with optional overrides.

    All positions are absolute, in the original Rule 30 coordinates. The
    right half of this row is enough because each queried ray is nonnegative.
    """
    events = [(t, x, 0, k) for k, (t, x) in enumerate(windows)]
    events.extend((t, x, 1, b) for t, x, b in edits)
    out = [None]*len(windows)
    now = 0
    # Read a site before forcing its level at that instant.
    for t, x, edit, k in sorted(events):
        if t < 0 or x < t:
            raise ValueError("expected tick >= 0 and site >= tick")
        word = sweep(word, t-now)
        now = t
        if edit:
            if k not in (0, 1):
                raise ValueError("expected a Boolean cell value")
            word = (word & ~(1 << (x-t))) | (k << (x-t))
        else:
            out[k] = word >> (x-t) & 1
    return tuple(out)


WRITE = ((65, 71), (65, 73), (65, 80), (65, 82))
PATH = ((1, 9), (64, 70), (64, 71), (64, 72), *WRITE,
        (128, 134), (143, 160), (143, 161), (192, 198))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("i", type=int)
    parser.add_argument("j", type=int)
    parser.add_argument("w", choices=(0, 1), type=int)
    parser.add_argument("d", choices=(0, 1), type=int)
    args = parser.parse_args()
    if min(args.i, args.j) < 0:
        parser.error("supply nonnegative counter inputs for forward replay")
    state = source(args.i, args.j, args.w, args.d)
    t = 2048*min(args.i, args.j)
    print("mask", state.mask, "first report", t)
    print("detector", alarm_time(args.i, args.j, args.w, args.d))
    print("after target flip", alarm_time(args.i, args.j, args.w, args.d, flip=True))
    print("tick  site  value")
    for (offset, site), value in zip(PATH, read(first_word(state), PATH)):
        print(f"{t+offset:4d}  {site:4d}  {value:5d}")


if __name__ == "__main__":
    main()
