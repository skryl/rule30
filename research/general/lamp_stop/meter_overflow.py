"""A stationary alarm from the first result of the recurring three-bit register."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_visit_three as three
from research.general.lamp_stop import borrow_dock as dock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse

J = 2108
CHOICES = {
    ("wrap", 1): (0x101E74D, "00212321303211303213021302130"),
    ("wrap", 0): (0x2101E74D, "11303230212300212302130213021"),
    ("high", 1): (0x58F974F9, "121212121230300212303002123030"),
    ("high", 0): (0x18F974F9, "030303030321211303212113032121"),
}


@lru_cache(maxsize=4)
def receiver(mode, accept):
    """This entire patch is independent of the loaded three bits."""
    if (mode, accept) not in CHOICES:
        raise ValueError("mode must be wrap or high and accept must be binary")
    plate, pairs = CHOICES[mode, accept]
    anchor = dock.terminal(30)
    d = len(pairs)
    left = _inverse(anchor.data, d, pairs)
    start = anchor.start-4*d
    data = left + f"{plate:0{d+1}b}"
    if start + len(data) != J+1:
        raise AssertionError("wrong receiver alignment")
    return start, data


def install(k, mode="wrap", accept=1):
    """Only the cells J+1, J+3 and J+5 vary with k."""
    start, data = receiver(mode, accept)
    source = three.compact(k)
    return Row(data + source.data, start, "01", source.right)


@dataclass(frozen=True)
class Report:
    operand: int
    generated: int
    station: int
    hits: tuple[int, ...]
    next_input: int | None
    next_output: int | None


def replay(k, mode="wrap", accept=1, *, flip=False, reuse=True, backend="auto"):
    """Read every detector window, checking the three-bit register separately.

    The optional diagnostic flip changes just the generated high cell at
    tick five, after sampling that result. No edit is used in ordinary runs.
    """
    row = install(k, mode, accept)
    _, pairs = CHOICES[mode, accept]
    d = len(pairs)
    edit = (5, J+6) if flip else None
    queries = [(0, J+1, 5), (5, J+6, 5)]
    queries += [(t, J-d+t, 2) for t in range(d)]
    queries += [(d, J, 1)]
    if reuse:
        queries += [(t, J+1+t, 5) for t in (three.PERIOD, three.PERIOD+5)]
    _, words = sample(row, sorted(queries), backend, flip=edit)
    drive = "".join(str(int(w[::-1], 2)) for w in words if len(w) == 2)
    registers = [three.read(w) for w in words if len(w) == 5]
    contact = next(int(w) for w in words if len(w) == 1)
    if drive != pairs:
        raise AssertionError((drive, pairs))
    value = (k+1) % 8
    expect = [k % 8, value]
    if reuse:
        changed = value ^ (4 if flip else 0)
        expect += [changed, (changed+1) % 8]
    if registers != expect:
        raise AssertionError((registers, expect))
    alarm_time = 13690+d
    windows = ((t, dock.SITE, len(dock.MARKER)) for t in range(alarm_time+79))
    engine, alarms = sample(row, windows, backend, flip=edit)
    hits = tuple(t for t, word in enumerate(alarms) if word == dock.MARKER)
    actual = int(value == 0) if mode == "wrap" else value >> 2
    if contact != (actual ^ flip ^ accept) or hits != (() if contact else (alarm_time,)):
        raise AssertionError((contact, hits, actual, flip, accept))
    return engine, Report(registers[0], registers[1], contact, hits,
                          registers[2] if reuse else None, registers[3] if reuse else None)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("k", type=int, help="initial register value, reduced modulo 8")
    p.add_argument("--mode", choices=("wrap", "high"), default="wrap")
    p.add_argument("--accept", choices=(0, 1), type=int, default=1)
    p.add_argument("--flip", action="store_true", help="diagnostic change of the result high bit")
    p.add_argument("--quick", action="store_true", help="omit the next register cycle")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    print(*replay(args.k, args.mode, args.accept, flip=args.flip,
                  reuse=not args.quick, backend=args.backend))


if __name__ == "__main__":
    main()
