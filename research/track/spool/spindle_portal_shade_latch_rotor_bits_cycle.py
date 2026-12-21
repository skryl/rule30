"""Three positive pins, an eight-state test, a positive parity field and a second test.

The synchronization strip is made of paired swaps. It preserves the
computed Boolean and zero count on both branches. Only initial cells
are prepared. Both observations and subsequent visits use one orbit.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_quartet as quartet
from research.bobbin.relay import bobbin_relay_rail_twin_quartet_binary as binary
from research.bobbin.relay import bobbin_relay_rail_twin_quartet_weight as weight
from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_twin_race import PULSE, _Compiler
from research.general.grid_revisit.grid_revisit_clock_rail_restart import KEEP
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor_bits import RAW, TRACE
from research.track.spool.spindle_portal_shade_latch_rotor_control import ACTS
from research.track.spool.spindle_portal_shade_latch_rotor_decision import append
from research.track.spool.spindle_portal_shade_latch_rotor_feed_return import install, replay


@lru_cache(maxsize=12)
def _lead(code, mask):
    if set(code)-ACTS.keys():
        raise ValueError("expected commands in APQTR")
    elapsed = sum(len(ACTS[k].trace) for k in code)
    c = _Compiler()
    c.append(0, 0, TRACE[::-1])
    for key in "A"+code+"A"*(8*((-elapsed) % 15)):
        op = ACTS[key]
        c.append(op.word, op.width, op.trace[::-1])
    append(c, mask)
    c.append(KEEP, 19, PULSE[:4])
    c.append(*quartet.ENTER[:2], PULSE*3+PULSE[:3])
    assert c.depth % 15 == 7
    blocks = 2*(c.depth//30+2)
    for _ in range(blocks):
        c.append(*quartet.WORDS["S"][:2], "")
    assert c.planes == masks(PULSE*(c.depth//15)+PULSE[:7])
    selector, end = quartet._pack(quartet.SELECT[0], 7)
    assert end % 15 == 6
    prefix = binary.literal("1")*2+selector+f"{c.word:0{c.width}b}"
    return prefix, c.depth+45*blocks+4769


def source(x, y, z, code, mask, program, period="0"):
    if any(a not in (0, 1) for a in (x, y, z)):
        raise ValueError("expected three binary inputs")
    prefix, tick = _lead(code, mask)
    raw = RAW.translate(str.maketrans("xyz", f"{int(x)}{int(y)}{int(z)}"))
    bits = prefix+raw[::-1]+"00"
    return weight._append(Row(bits, 1-len(bits)), (tick, len(bits)), 0, program, period)


def main():
    cli = ArgumentParser(description=__doc__)
    for k in "xyz":
        cli.add_argument(k, type=int, choices=(0, 1))
    cli.add_argument("first")
    cli.add_argument("gate", type=lambda s: int(s, 0))
    cli.add_argument("program")
    cli.add_argument("flag", type=int, choices=(0, 1))
    cli.add_argument("second")
    cli.add_argument("mask", type=lambda s: int(s, 0))
    cli.add_argument("--visits", type=int, default=4)
    cli.add_argument("--backend", default="auto")
    a = cli.parse_args()
    q = source(a.x, a.y, a.z, a.first, a.gate, a.program)
    m = install(q, len(a.program), a.flag, a.second, a.mask)
    engine, count, parity, states, decision, visits = replay(m, a.visits, a.backend)
    print(engine, "first operand sites", *q.pins(0))
    print("count", count, "parity", parity, "states", *states)
    print("decision", decision, "visits", visits)


if __name__ == "__main__":
    main()
