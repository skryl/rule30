"""Execute a serial program from the live high-digit write on a finite board."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_digit as digit
from research.general.grid_revisit.grid_revisit_majority_higher import Panel, payload
from research.general.grid_revisit.grid_revisit_majority_lever import HEADER, PILOT, index
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lamp_stop import borrow, borrow_script
from research.general.lookup import weighted
from research.general.orbits.orbits import sample


@lru_cache(maxsize=12)
def install(k, weights, data, jobs):
    """Program arrival with a high-index digit on the first of two rays."""
    j = index(k)
    if j % 2:
        raise ValueError("serial handoff requires an even first changed ray")
    if data not in (0, 1):
        raise ValueError("expected a data bit")
    wire = "0" + borrow.fit(borrow_script.code(jobs))[::-1]
    staged = unscan("0"*(j//2+1), "0"*(j+1)+str(data)+wire)
    raw = HEADER + unscan(PILOT, staged)
    receiver = payload(Panel(int(raw[::-1], 2), len(raw), ()), 0)
    return weighted.launch((1,)+tuple(w << (k+2) for w in weights), receiver)


@dataclass(frozen=True)
class Log:
    backend: str
    tick: int
    site: int
    marker: int
    digit: int
    registers: str
    control_ray: str
    operands: tuple[str, ...]


def replay(k, weights, value, bit, data, jobs, *, flip_stage=None, flip_marker=False,
           backend="auto"):
    """Read a single unedited run, or apply the specified diagnostic flips.

    A zero weighted sum executes the programmed suffix. An odd sum makes
    the entire moving register line insensitive to the marker. No claim is
    made that the odd branch executes the same commands.
    """
    if bit not in (0, 1):
        raise ValueError("expected a marker bit")
    weights = tuple(weights)
    jobs = tuple(jobs)
    launch = install(k, weights, data, jobs)
    x = launch.row((value << 1) | bit)
    count = sum(w*((value >> r) & 1) for r, w in enumerate(weights))
    n = launch.cut + digit.WIDTH[0]
    t = launch.ticks + digit.DELAY[0] + 48*(count << k) + 104
    j = index(k)
    tick = t+j//2+1
    site = tick-(n+14+j)
    probes = [(t, t-n-12, 1), (t, t-n-13-j, 1)]
    edits = [(t, t-n-12)] if flip_marker else []
    offsets = [0]
    for job in jobs:
        offsets.append(offsets[-1]+job.ticks())
    if flip_stage is not None:
        if flip_stage not in range(len(jobs)):
            raise ValueError("expected a stage before the end of the program")
        u = offsets[flip_stage]
        edits.append((tick+u, site-u))
    for u in range(offsets[-1]):
        probes.append((tick+u, site-u-3, 4))
    probes.append((tick+offsets[-1], site-offsets[-1]-1, 2))
    used, cells = sample(x, probes, backend, flips=edits)
    ray = "".join(s[-1] for s in cells[2:])
    return Log(used, tick, site, int(cells[0]), int(cells[1]),
               "".join(ray[u] for u in offsets), ray, tuple(s[:2] for s in cells[2:-1]))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--k", type=int, default=1)
    p.add_argument("--backend", default="auto")
    p.add_argument("--data", choices=(0, 1), type=int, default=1)
    p.add_argument("--flip-stage", type=int)
    p.add_argument("jobs", nargs="*", type=borrow_script.parse)
    args = p.parse_args()
    jobs = args.jobs or [borrow_script.parse(w) for w in ("6:1", "000", "6:1", "6:0", "6:1")]
    for high in (0, 1):
        for marker in (0, 1):
            r = replay(args.k, (1,), high, marker, args.data, jobs, flip_stage=args.flip_stage,
                       backend=args.backend)
            print(r.backend, "marker pin", marker, "high digit", high,
                  "tick", r.tick, "site", r.site, "registers", r.registers)


if __name__ == "__main__":
    main()
