"""Four post-computation one-cell tests of an autonomous westbound packet."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET
from research.watch_head_canal.meter_thirteen_cycle.watch_head_canal_meter_thirteen_cycle import RHYTHM
from research.watch_head_canal.twin_gate.watch_head_canal_twin_gate import PAIRS, PROGRAM, date, install, read

TAIL = 0x682D119033FC8A
# Probe tick, site relative to D, packet tick on the intervened continuing input.
PROBES = {"gate": (87, 7, 244), "west": (129, -22, 205),
          "early": (386, -21, 465), "late": (399, -21, 478)}


def distance(n):
    if n < 0:
        raise ValueError("distance parameter must be nonnegative")
    return 451+533*n


def board(uv, n=0, right="0"):
    if uv not in PAIRS:
        raise ValueError("expected two input bits")
    source = install(uv+str(1-int(uv[0])))
    return Row(source.data+f"{TAIL:0505b}"[::-1], distance(n)-163, source.left, right)


@dataclass(frozen=True)
class Run:
    runner: str
    gates: str
    tapes: tuple[str, ...]
    local: int | None
    probes: str
    flips: tuple[tuple[int, int], ...]
    packet: int | None
    fire: int | None
    alarm: int | None


def ends(trace):
    i = trace.find("1001")
    return i+3 if i >= 0 else None


def replay(uv="00", *, n=0, flip=None, right="0", backend="auto"):
    row = board(uv, n, right)
    d = distance(n)
    if flip is not None and flip not in PROBES:
        raise ValueError("unknown probe")
    flips = () if flip is None else ((PROBES[flip][0], d+PROBES[flip][1]),)
    through = 1776+1677*n
    windows = [(t, -3, 20) for t in range(through+1)]
    windows.extend((t, d-3, 30) for t in range(85))
    windows.extend((t, d+j, 1) for t, j, _ in PROBES.values())
    windows.extend((t, d-41, 17) for t in range(17, 479))
    windows.sort()
    runner, raw = sample(row, windows, backend, flips=flips)
    cells = {(t, j): s for (t, j, _), s in zip(windows, raw)}

    gates = cells[17, d-3][29]+cells[17, d-3][25]
    local = ends("".join(cells[t, d-3][0] for t in range(85)))
    tapes = []
    for k in range(15):
        tapes.append(read(cells[date(k), d-3], k))
        if not tapes[-1]:
            break
    # Samples at a probe's tick precede any requested change.
    probes = "".join(cells[t, d+j] for t, j, _ in PROBES.values())
    packet = next((t for t in range(17, 479) if cells[t, d-41][:2] == "01"), None)
    fire = next((t for t in range(through+1) if cells[t, -3][3:5] == "01"), None)
    trace = "".join(cells[t, -3][0] for t in range(through+1))
    alarm = ends(trace)

    # All input-dependent checks are performed after sampling the raw orbit.
    u, v = map(int, uv)
    a, b = map(int, gates)
    assert (a, b) == (u ^ v, v & (1-u))
    assert local == (None if b else 71+13*a)
    assert tapes == [s for _, s in PROGRAM.states(f"{a}1{1-b}0", 14)]
    natural = ("0000" if b else "1101" if a else "1111")
    count = len(PROBES) if flip is None else list(PROBES).index(flip)+1
    assert probes[:count] == natural[:count]
    if flip is None:
        expected = None if b else 465+13*a
    else:
        expected = PROBES[flip][2] if b else None
    assert packet == expected
    assert fire == (None if packet is None else packet+129*(10+13*n))
    if packet is not None:
        assert int(cells[packet, d-41][1:][::-1], 2) == PACKET
        assert int(cells[fire, -3][4:][::-1], 2) == PACKET
    assert alarm == (None if fire is None else fire+8)
    assert next((i for i, b in enumerate(trace) if b != RHYTHM[i % 13]), None) == alarm
    return Run(runner, gates, tuple(tapes), local, probes, flips, packet, fire, alarm)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("input", nargs="?", choices=PAIRS)
    cli.add_argument("--n", type=int, default=0)
    cli.add_argument("--flip", choices=PROBES)
    cli.add_argument("--right", default="0")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for uv in PAIRS if args.input is None else (args.input,):
        r = replay(uv, n=args.n, flip=args.flip, right=args.right, backend=args.backend)
        print(uv, r.runner, "AB", r.gates, "local 1001 by 84", r.local, "probes", r.probes,
              "edits", r.flips, "packet", r.packet, "first 01", r.fire, "first 1001", r.alarm)
