"""A high Solo port cannot admit a later westbound arrival."""
from argparse import ArgumentParser

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits, strip
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.solo.watch_head_canal_solo import PAD

BOOT = (0, 1, 0, -1, 0)
EAST = (0, -1, 0, -1, 0, -1, -2, 2, 2, 1, 2)
START = -36


def location(t):
    if t < 0:
        raise ValueError("negative tick")
    if t < 5:
        return -32+BOOT[t]
    q, r = divmod(t-5, 11)
    return -33+q+EAST[r]


def phase(t):
    return (location(t)-116-25*t) % 137


def row(suffix=""):
    return Row(bits(PAD, 32)+"1"+binary(suffix), -32, strip(-32-116-137, 137)[::-1])


def replay(through, suffix="", backend="auto", *, west_flip=None):
    """Read the bridge from site −36. A diagnostic can disturb its west."""
    if through < 0:
        raise ValueError("negative tick")
    if west_flip is not None and west_flip[1] >= START:
        raise ValueError("diagnostic change must be west of the bridge")
    x = row(suffix)
    windows = [(t, START-1, 9+t//11) for t in range(through+1)]
    engine, readings = sample(x, windows, backend, flip=west_flip)
    report = []
    intact = True
    for (t, i, width), data in zip(windows, readings):
        expected = strip(i-116-25*t, width)
        positions = (i+k for k in range(1, width) if data[k] != expected[k])
        first = next(positions, None)
        if intact and first != location(t):
            raise AssertionError(("wrong first discrepancy", t, location(t), first))
        report.append(first)
        if expected[0] != data[0] or west_flip == (t, START-1):
            intact = False
    return engine, report


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--through", type=int, default=2048)
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    arg.add_argument("--suffix", default="11000010101")
    args = arg.parse_args()
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    name, report = replay(args.through, args.suffix, args.backend)
    print(name, len(report), "rows, closest departure", min(report),
          "at tick", report.index(min(report)))
    print("first five phases", *(phase(t) for t in range(5)))
    print("repeating phases", *(phase(t) for t in range(5, 16)))


if __name__ == "__main__":
    main()
