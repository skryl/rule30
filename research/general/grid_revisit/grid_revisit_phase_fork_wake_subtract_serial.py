"""Replay one delayed command and up to three arbitrary-width decrements."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_route as route
from research.general.lamp_stop import borrow, double_borrow
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

DOUBLE = {
    "copy": route.COPY, "opposite": route.OPPOSITE,
    "second0": route.SECOND[0], "second1": route.SECOND[1],
}
TRIPLE = {
    "one": "03000033303303", "two": "00330333330000",
    "middle": "230002130", "both": "00002300002130",
}
PACKETS = ("0030300303", "3222013300")
MODES = ("single", *DOUBLE, *TRIPLE)


def code(bits, mode):
    if mode in TRIPLE:
        digits = TRIPLE[mode]+"".join(PACKETS[int(q)] for q in binary(bits))+"03310"
        return tuple(f"{int(d):02b}" for d in digits)
    if mode in DOUBLE:
        return double_borrow.packets(bits)
    if mode == "single":
        return borrow.program(bits)
    raise ValueError("unknown arithmetic mode")


@dataclass(frozen=True)
class Report:
    engine: str
    tick: int
    site: int
    gate: str
    results: tuple[str, ...]
    flags: tuple[int, ...]


def replay(bits, k, c, *, mode="two", flip=False, backend="auto"):
    """Report low-bit-first words. The raw third stream is complemented."""
    western = borrow.fit(code(bits, mode))
    pad = DOUBLE.get(mode, route.SINGLE)
    x = route.install(k, c, western, pad=pad)
    t = route.date(k, pad)
    j = t+route.J-pad[0]
    if flip and mode not in ("single", "two"):
        raise ValueError("contact-bit diagnostic available for single or two")
    edit = (t, j+1) if flip else None
    start = len(TRIPLE.get(mode, ""))
    if mode in TRIPLE:
        stride = 10
        data = ((2, 1, False), (6, 5, False), (11, 6, True))
        flags = ((2, 1, False), (11, 4, False), (13, 4, False))
    elif mode in DOUBLE:
        stride = 6
        data = ((3, 1, False), (3, 2, False))
        flags = ((0, 1, False), (2, 3, True))
    else:
        stride = 3
        data = ((1, 0, False),)
        flags = ((0, 1, False),)

    def probe(i, item):
        dt, di, _ = item
        offset = start+stride*i
        return t+offset+dt, j-offset+di, 1

    windows = {(t, j, 6)}
    windows.update(probe(i, item) for i in range(len(bits)) for item in data)
    windows.update(probe(len(bits), item) for item in flags)
    windows = sorted(windows)
    engine, samples = sample(x, windows, backend, flip=edit)
    values = dict(zip(windows, samples, strict=True))

    def read(i, item):
        return int(values[probe(i, item)]) ^ item[2]

    results = tuple("".join(str(read(i, item)) for i in range(len(bits))) for item in data)
    status = tuple(read(len(bits), item) for item in flags)
    return Report(engine, t, j, values[t, j, 6], results, status)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="operand in least-significant-bit-first order")
    parser.add_argument("k", type=int, help="request index divided by four")
    parser.add_argument("c", type=int, choices=(0, 1))
    parser.add_argument("--mode", choices=MODES, default="two")
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    print(replay(args.bits, args.k, args.c, mode=args.mode, flip=args.flip))
