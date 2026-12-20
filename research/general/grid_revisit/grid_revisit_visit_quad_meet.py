"""Countdown and rising count meet at a raw AND gate on one Rule 30 orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_visit_quad_toggle as toggle
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import TRACES
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


FENCE = "20020201222121222012201220"


def width(h):
    return 36 + 152*8*(h//9+1)


def install(h, j, backend="auto"):
    """Compile independent nonnegative initial counts h and j into one finite patch."""
    if h < 0 or j < 0:
        raise ValueError("expected nonnegative counts")
    source = toggle.install()

    def cut(turns, size):
        t = 96*turns
        return sample(source, [(t, t-size+1, size)], backend)[1][0]

    data = cut(j, 36+152*j) + cut(9-h%9, width(h))
    return Row(data, 1-len(data), source.left, source.right)


@dataclass(frozen=True)
class Contact:
    turn: int
    remaining: int
    outer: int
    active: int
    toggle: int
    output: int


def _trits(values):
    return "".join(str(min(2, int(v, 2))) for v in values)


def replay(h, j, *, flip_at=None, beyond=0, backend="auto"):
    """Replay the full countdown and watch the outer count for extra turns.

    The optional diagnostic flips a single cell at the start of one turn.
    All contact and output samples for that turn happen after the flip.
    """
    row = install(h, j, backend)
    if beyond < 0:
        raise ValueError("expected nonnegative extra turns")
    w = width(h)
    edit = None
    if flip_at is not None:
        if not 0 <= flip_at <= h or j+flip_at == 0:
            raise ValueError("edit requires a live turn and a positive outer count")
        t = 96*flip_at
        edit = t, t-w-29

    # Sample every input trit through the fence and every outer trit through M0.
    windows = [(t, t-w+1, 2) for t in range(96*h+len(FENCE))]
    for k in range(h+beyond+1):
        t = 96*k
        r = w + 36 + 152*(j+k)
        windows.extend((u, u-r+1, 2) for u in range(t, t+12*(j+k)+len(TRACES[0])))
        if k <= h:
            windows.extend(((t+39, t+39-w-30, 3), (t+40, t+40-w-30, 1)))
    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    name, values = sample(row, [windows[i] for i in order], backend, flip=edit)
    raw = [""]*len(values)
    for i, value in zip(order, values):
        raw[i] = value
    it = iter(raw)
    front = _trits(next(it) for _ in range(96*h+len(FENCE)))
    if front != Q*(8*h)+FENCE:
        raise RuntimeError("incomplete incoming pulse train or missing fence")
    contacts = []
    outer = []
    for k in range(h+beyond+1):
        train = _trits(next(it) for _ in range(12*(j+k)+len(TRACES[0])))
        if train != Q*(j+k)+TRACES[0]:
            raise RuntimeError(f"outer pulse train changed at turn {k}")
        outer.append((len(train)-len(TRACES[0]))//12)
        if k <= h:
            c, b, a = map(int, next(it))
            if c != b:
                raise RuntimeError("two copies of the toggle disagree")
            remaining = (len(front[96*k:])-len(FENCE))//96
            contacts.append(Contact(k, remaining, outer[-1], a, 1-b, int(next(it))))
    return name, contacts, outer


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, help="initial countdown")
    parser.add_argument("j", type=int, help="initial rising count")
    parser.add_argument("--flip-at", type=int, help="diagnostic toggle flip on this turn")
    parser.add_argument("--beyond", type=int, default=3, help="extra rising-count checks")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, contacts, outer = replay(**vars(args))
    print("runner", name)
    print("turn  remaining  outer  active  toggle  output")
    for c in contacts:
        print(f"{c.turn:4} {c.remaining:10} {c.outer:6} {c.active:7} {c.toggle:7} {c.output:7}")
    print("later outer counts", outer[len(contacts):])


if __name__ == "__main__":
    main()
