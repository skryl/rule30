"""Use a generated eight-state predicate for repeated count updates on periodic stock.

The arithmetic input, script and truth table are loaded only at time
zero. The number of samples does not affect the initial row. An optional
one-cell intervention is a separate diagnostic.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twin_race import PULSE
from research.general.grid_revisit.grid_revisit_clock_rail_restart import KEEP
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_binary import record
from research.track.spool.spindle_portal_shade_latch_rotor import state
from research.track.spool.spindle_portal_shade_latch_rotor_control import (
    ACTS, compile_map, prepare,
)
from research.track.spool.spindle_portal_shade_latch_rotor_decision import append


@dataclass(frozen=True)
class Drive:
    row: Row
    header: tuple
    tick: int
    ray: int

    @property
    def decision(self):
        # n+167 at time t+112, four ticks before the marker at n+187.
        return self.tick-4, self.tick-4-(self.ray-20)

    def probe(self, k, r=0):
        t = self.tick+495*k+15*r
        return t, t-(self.ray+713*k-1), 1


def frames(m, code):
    t, d = 203+495*m, 281+713*m
    yield t, t-d-8, 9
    for key in code:
        op = ACTS[key]
        t += len(op.trace)
        d += op.width
        yield t, t-d-8, 9


def install(data, flag, code, mask):
    if set(data)-set("01"):
        raise ValueError("expected binary data")
    if set(code)-ACTS.keys():
        raise ValueError("expected commands in APQTR")
    m = len(data)
    elapsed = sum(len(ACTS[x].trace) for x in code)
    # A full turn is an identity on all states and adds 16 ticks.
    padded = code+"A"*(8*((-elapsed) % 15))
    c = prepare(m, flag, padded)
    append(c, mask)
    c.append(KEEP, 19, PULSE[:4])
    tick, ray = c.depth, 22+713*m+c.width
    assert tick % 15 == 4
    period = c.period()
    # Use the common bound in Drive.exterior even if the inverse carry
    # synchronizes earlier. Neither the data nor the predicate moves it.
    space = ray+713*((tick+119)//120)
    extra = space-(c.width+22+713*m)
    assert extra >= 0 and extra % 713 == 0 and period == record("0")[::-1]
    bits = f"{c.word:0{c.width}b}"+"".join(record(b) for b in reversed(data))+f"{KEEP:019b}000"
    bits = period[::-1]*(extra//713)+bits
    return Drive(Row(bits, 1-len(bits), period, "0"), tuple(frames(m, code)), tick, ray)


def replay(drive, k, *, flip=False, backend="auto"):
    """Return register frames, decision, visit bits and last count samples."""
    if k < 1:
        raise ValueError("expected at least one visit")
    probes = [*drive.header, (*drive.decision, 1)]
    probes += [drive.probe(j) for j in range(1, k)]
    probes += [drive.probe(k, r) for r in range(k+1)]
    engine, raw = sample(drive.row, probes, backend, flip=drive.decision if flip else None)
    i = len(drive.header)
    return engine, tuple(raw[:i]), raw[i], "".join(raw[i+1:i+1+k]), "".join(raw[i+k:])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("data")
    p.add_argument("flag", type=int, choices=(0, 1))
    p.add_argument("code")
    p.add_argument("mask", type=lambda s: int(s, 0))
    p.add_argument("visits", type=int)
    p.add_argument("--tables", action="store_true",
                   help="read code as a comma-separated list of eight-digit maps")
    p.add_argument("--flip", action="store_true")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    code = "".join(map(compile_map, args.code.split(","))) if args.tables else args.code
    d = install(args.data, args.flag, code, args.mask)
    engine, words, bit, visits, last = replay(d, args.visits, flip=args.flip, backend=args.backend)
    if args.tables:
        cuts = [0]
        for f in args.code.split(","):
            cuts.append(cuts[-1]+len(compile_map(f)))
        words = [words[i] for i in cuts]
    print(engine, "states", *map(state, words))
    print("decision at", d.decision, bit, "flip after sample", args.flip)
    print("visits", visits, "final count through first low", last[:last.index("0")+1])


if __name__ == "__main__":
    main()
