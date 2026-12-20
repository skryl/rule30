"""Read a live Rule 30 countdown, a three-bit register and its two marker ports."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import TRACES, unscan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PLATE = 0x777F25A0852FD05B30


def copies(count):
    if count < 0:
        raise ValueError("expected a nonnegative count")
    return (8*count+2)//3


def skip(count):
    return 3*copies(count)-8*count


def install(count):
    """A finite row with an initial alignment of zero, one or two pulses."""
    plate = unscan(Q*skip(count), f"{PLATE:073b}"[::-1])
    word = plate[::-1] + f"{0x3e28:014b}"*(4*copies(count)) + f"{0xf47f:016b}"
    return Row(word, 1-len(word))


@dataclass(frozen=True)
class Report:
    tick: int
    marker: int
    flag: int
    low: int
    middle: int
    register: int
    output: int | None
    suffix: str | None


def _decode(bits, short=False):
    trits = "".join(str(min(2, int(w, 2))) for w in bits)
    hits = [i for i, m in enumerate(TRACES) if trits.startswith(m[:5] if short else m)]
    if len(hits) != 1:
        raise RuntimeError(f"expected one standard marker, saw {trits!r}")
    return hits[0]


def replay(count=16, *, edit=None, at=None, backend="auto"):
    """Optional intervention changes one cell after inspecting the selected visit.

    Stop after that visit. No assumption of later return is made for edited
    trajectories. For this visit the first marker is identified from its
    five-trit prefix up to and including the edit tick.
    """
    row = install(count)
    n = 16+56*copies(count)
    if at is None:
        at = count
    if edit not in (None, "flag", "low") or not 0 <= at <= count:
        raise ValueError("expected a flag or low edit and a visit in range")
    windows, flip = [], None
    visits = []
    for j in range(at+1):
        base = 12*skip(count)+96*j
        t = base+13
        changed = edit is not None and j == at
        length = 5 if changed else 12
        if changed:
            flip = t, t-n-(12 if edit == "flag" else 14)
        visits.append((t, changed, length))
        windows.extend((s, s-n-13, 2) for s in range(base+9, base+9+length))
        windows.extend(((t, t-n-16, 5), (t+2, t+2-n-16, 2), (t+2, t+2-n-60, 1)))
        if j % 8 == 0:
            windows.extend((s, s-n-72, 2) for s in range(base+47, base+59))
            windows.append((base+47, base+47-n-88, 16))
    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    engine, values = sample(row, [windows[i] for i in order], backend, flip=flip)
    raw = [""]*len(values)
    for i, v in zip(order, values):
        raw[i] = v
    it = iter(raw)
    result = []
    for j, (t, changed, length) in enumerate(visits):
        first = _decode([next(it) for _ in range(length)], changed)
        middle, _, low, _, flag = map(int, next(it))
        pair = next(it)
        register = int(next(it)+pair, 2)
        second = suffix = None
        if j % 8 == 0:
            second = _decode([next(it) for _ in range(12)])
            suffix = next(it)[::-1]
        result.append(Report(t, first, flag, low, middle, register, second, suffix))
    return engine, result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", nargs="?", type=int, default=16)
    parser.add_argument("--edit", choices=("flag", "low"))
    parser.add_argument("--at", type=int, help="last visit, defaults to exhaustion")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, visits = replay(args.count, edit=args.edit, at=args.at, backend=args.backend)
    print("runner", engine)
    print("visit  tick  M  flag  low  middle  after  second")
    for j, v in enumerate(visits):
        marker = "-" if v.output is None else f"M{v.output}"
        print(f"{j:>5} {v.tick:>5}  {v.marker}     {v.flag}    {v.low}       {v.middle}"
              f"    {v.register:03b}  {marker}")
    if args.edit:
        print("edited", args.edit, "at tick", visits[-1].tick, "after sampling")


if __name__ == "__main__":
    main()
