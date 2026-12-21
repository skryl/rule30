"""Return from positive parity and count instructions to the eight-state register.

The second program, its flag and its terminal mask are fixed at initialization.
Every reported value is read from raw cells on one orbit.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_quartet_weight as weight
from research.bobbin.relay.bobbin_relay_rail_twin_race import PLUS, PULSE, _Compiler
from research.general.grid_revisit.grid_revisit_clock_rail_restart import KEEP
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade import CLOCK, PLATE
from research.track.spool.spindle_portal_shade_latch import SUM, TRACE
from research.track.spool.spindle_portal_shade_latch_rotor import DOCK, FRONT, PORT, state
from research.track.spool.spindle_portal_shade_latch_rotor_control import ACTS, compile_map
from research.track.spool.spindle_portal_shade_latch_rotor_decision import append
from research.track.spool.spindle_portal_shade_latch_rotor_drive import Drive


@lru_cache(maxsize=12)
def prepare(t, flag, code, mask):
    if flag not in (0, 1) or set(code)-ACTS.keys() or t % 15 != 6:
        raise ValueError("expected a binary flag, code over APQTR and phase six")
    c = _Compiler()
    c.append(0, 0, PULSE*(t//15)+PULSE[:t % 15])
    # The pair exit yields the complement of parity. PLUS charges on low.
    c.append(0x3D40C45F0A8B8F0615261DF, 92, PULSE*5+PULSE[:1])
    c.append(PLUS, 713, PULSE*33)
    c.append(PLATE[0], 89, CLOCK[::-1]*4)
    c.append(SUM, 90, TRACE[::-1])
    c.append(*FRONT[flag], DOCK[::-1])
    word, width, history = PORT[flag]
    c.append(word, width, history[::-1])
    assert c.depth == t+770 and c.width == 1064+9
    elapsed = sum(len(ACTS[x].trace) for x in code)
    for k in code+"A"*(8*((-elapsed) % 15)):
        op = ACTS[k]
        c.append(op.word, op.width, op.trace[::-1])
    append(c, mask)
    c.append(KEEP, 19, PULSE[:4])
    ray = c.width
    assert c.depth % 15 == 7
    period = c.period()
    extra = ray+713*((c.depth+119)//120)-c.width
    assert extra >= 0 and extra % 713 == 0
    bits = period[::-1]*(extra//713)+f"{c.word:0{c.width}b}"
    return bits, period, c.depth, ray


@dataclass(frozen=True)
class Return:
    source: weight.Weight
    length: int
    drive: Drive


def install(source, length, flag, code, mask):
    t, n = source.port(length)
    if len(source.row.data) != n:
        raise ValueError("expected a cut immediately after the last explicit input")
    bits, period, clock, ray = prepare(t, flag, code, mask)
    bits += source.row.data
    row = Row(bits, 1-len(bits), period, "0")
    t, n = t+770, n+1064
    frames = [(t, t-n-8, 9)]
    for k in code:
        op = ACTS[k]
        t += len(op.trace)
        n += op.width
        frames.append((t, t-n-8, 9))
    return Return(source, length, Drive(row, tuple(frames), clock, source.port(length)[1]+ray))


def replay(machine, visits, backend="auto"):
    if visits < 1:
        raise ValueError("expected at least one visit")
    source, length, d = machine.source, machine.length, machine.drive
    t, n = source.port(length)
    group = []
    for i in range(source.bound+length+1):
        tick = t+15*i+10
        group.append(((tick, tick-n+2, 1), (tick+8, tick+8-n+1, 1)))
    contacts = [d.probe(j) for j in range(1, visits+1)]
    probes = sorted([q for pair in group for q in pair]+list(d.header)+[(*d.decision, 1)]+contacts)
    engine, samples = sample(d.row, probes, backend)
    raw = dict(zip(probes, samples, strict=True))
    count = next(i for i, (q, _) in enumerate(group) if raw[q] == "0")
    parity = int(raw[group[count][1]])
    labels = tuple(state(raw[q]) for q in d.header)
    return engine, count, parity, labels, int(raw[(*d.decision, 1)]), "".join(raw[q] for q in contacts)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("program", help="positive operands in chronological order")
    cli.add_argument("flag", type=int, choices=(0, 1))
    cli.add_argument("code")
    cli.add_argument("mask", type=lambda s: int(s, 0))
    cli.add_argument("--first", nargs=4, metavar=("DATA", "FLAG", "CODE", "MASK"))
    cli.add_argument("--tables", action="store_true", help="comma-separated maps for the return")
    cli.add_argument("--visits", type=int, default=4)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    if args.first:
        data, b, g, mask = args.first
        source = weight.connected(data, int(b), g, int(mask, 0), args.program)
    else:
        source = weight.direct(0, args.program)
    code = "".join(map(compile_map, args.code.split(","))) if args.tables else args.code
    m = install(source, len(args.program), args.flag, code, args.mask)
    engine, i, p, states, answer, visits = replay(m, args.visits, args.backend)
    print(engine, "count", i, "parity", p, "return", states[0], "last state", states[-1])
    print("decision", answer, "visits", visits)


if __name__ == "__main__":
    main()
