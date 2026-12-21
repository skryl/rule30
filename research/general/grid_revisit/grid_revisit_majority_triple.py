"""Arithmetic on the next tick after the moving count-digit test.

Only the diagnostic probes use the terminal time or least significant digit.
The weighted board, instructions and optional fixed receiver are installed
before evaluating the input. A requested intervention is a separate replay.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from research.general.grid_revisit import grid_revisit_majority_scan as scan
from research.general.grid_revisit import grid_revisit_majority_shift as shift
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def operation(j, h, d, e):
    """Predicted selected output from three memory bits at the cut."""
    return e ^ (h | d, h & (1-d), 1-d, h ^ d)[j % 4]


@dataclass(frozen=True)
class Trace:
    engine: str
    tick: int
    site: int
    offset: int
    memory: str
    clock: tuple[str, ...]
    incoming: str
    generated: str
    following: str
    output: int
    trigger: int
    selector: int
    branch: int
    alarm: bool | None

    def failed(self):
        return self.generated != ("01" if self.clock[-1] == "00" else "00")


def probe(row, tick, site, offset, *, alarm=None, edit=None, original=False, backend="auto"):
    """Read the initial three cells, transition and successor on a single orbit."""
    if offset < 0:
        raise ValueError("negative offset")
    if edit not in (None, "west", "east", "repair", "trigger"):
        raise ValueError("choose west, east, repair or trigger")
    t = offset//2
    q = site-t
    entry = (tick, site-offset-3, offset+9)
    early = [(tick+1+i, site+1-i, 2) for i in range(t+1)]
    generated = (tick+t+2, q-2, 4)
    target = q+1-offset%2
    following = (tick+t+3, q-1, 4)
    branch = (tick+t+4, target, 1)
    probes = [entry]+early+[generated, following, branch]
    if alarm is not None:
        probes.append((alarm, shift.dock.SITE, len(shift.dock.MARKER)))
    engine, samples = sample(row, probes, backend)
    data, clock, live = samples[0], tuple(samples[1:t+2]), samples[t+2]
    if data[3:3+offset] != "0"*offset:
        raise AssertionError("expected a clear approach")
    if original:
        if data[-6:-2] != "1000" or offset == 1:
            raise AssertionError("unexpected unshifted entry")
    else:
        if data[-6:-2] not in ("1110", "1111", "1101"):
            raise AssertionError("expected an active pair")
        if not offset and data[-2:] != "00":
            raise AssertionError("the zero gap needs the eastern guard")
    if edit:
        if edit == "trigger":
            edit = "west" if offset%2 else "east"
        normal = "01" if clock[-1] == "00" else "00"
        changes = [(generated[0], q+i) for i, side in enumerate(("west", "east"))
                   if edit == side or (edit == "repair" and live[i+2] != normal[i])]
        engine, samples = sample(row, probes, backend, flips=changes)
    later = samples[t+3]
    return Trace(engine, tick, site, offset, data[2::-1], clock, live[:2], live[2:],
                 later[:2], int(later[1-offset%2]), int(live[3-offset%2]),
                 int(later[3-offset%2]), int(samples[t+4]),
                 None if alarm is None else samples[-1] == shift.dock.MARKER)


def raw(offset, h, d, e, *, edit=None, backend="auto"):
    """One prescribed three-cell contact, without a weighted launcher."""
    if any(b not in (0, 1) for b in (h, d, e)):
        raise ValueError("expected three bits")
    row = Row(f"{e}{d}{h}"+"0"*offset+"1110", -offset-3, "01")
    return probe(row, 0, 0, offset, edit=edit, backend=backend)


def replay(weights, value, *, digit=None, radius=8, jobs=(), alarm=False,
           original=False, edit=None, backend="auto"):
    """The unedited orbit is exactly the one used by the shifted receiver."""
    if alarm and (backend == "python" or (backend == "auto" and not shift.EXE.is_file())):
        raise RuntimeError("build orbit_fast to install the stationary receiver")
    weights = tuple(weights)
    if original:
        if alarm or jobs:
            raise ValueError("the unshifted board has no stationary receiver or script")
        board = scan.install(weights, 2*radius-1)
        row = board.row(value << 1)
    else:
        board = shift.install(weights, radius, tuple(jobs), alarm)
        row = board.row(value)
    i = sum(w*((value >> k) & 1) for k, w in enumerate(weights))
    if digit is None:
        digit = (i & -i).bit_length()-1 if i else 0
    if digit < 0 or i % (1 << digit):
        raise ValueError("the selected digit requires the lower bits to be zero")
    j = scan.index(digit) if original else shift.index(digit)
    if j+2 >= 2*radius:
        raise ValueError("increase the common track radius")
    if original:
        tick = board.ticks+scan.digit.DELAY[0]+48*i+104
        site = tick-board.cut-scan.digit.WIDTH[0]-12
        return probe(row, tick, site, j, original=True, edit=edit, backend=backend)
    return probe(row, board.start+96*i, board.origin+96*i, j,
                 alarm=shift.dock.date(board.deadline) if alarm else None,
                 edit=edit, backend=backend)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("value", type=int)
    p.add_argument("--weights", type=int, nargs="+", default=(1, 2, 4, 8))
    p.add_argument("--digit", type=int)
    p.add_argument("--radius", type=int, default=8)
    p.add_argument("--alarm", action="store_true")
    p.add_argument("--original", action="store_true")
    p.add_argument("--edit", choices=("west", "east", "repair", "trigger"))
    p.add_argument("--backend", default="auto")
    print(replay(**vars(p.parse_args())))


if __name__ == "__main__":
    main()
