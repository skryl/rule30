"""Load three separate positive input pins into the ordinary binary eight-state frame."""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor import state
from research.track.spool.spindle_portal_shade_latch_rotor_control import ACTS, compile_map

RAW = "1zxzzxxyy1xx001000100"
TRACE = "020122"


@lru_cache(maxsize=12)
def _body(code):
    if set(code)-ACTS.keys():
        raise ValueError("expected instructions over APQTR")
    c = _Compiler()
    c.append(0, 0, TRACE[::-1])
    for k in "A"+code:
        op = ACTS[k]
        c.append(op.word, op.width, op.trace[::-1])
    return f"{c.word:0{c.width}b}"


def install(x, y, z, code):
    if any(a not in (0, 1) for a in (x, y, z)):
        raise ValueError("expected three binary operands")
    raw = RAW.translate(str.maketrans("xyz", f"{int(x)}{int(y)}{int(z)}"))
    data = _body(code)+raw[::-1]+"00"
    return Row(data, 1-len(data), "0", "0")


def frames(code):
    tick, ray = 8, 17
    yield tick, tick-ray-8, 9
    for k in code:
        op = ACTS[k]
        tick += len(op.trace)
        ray += op.width
        yield tick, tick-ray-8, 9


def replay(x, y, z, code, backend="auto"):
    row = install(x, y, z, code)
    engine, samples = sample(row, list(frames(code)), backend)
    return engine, tuple(map(state, samples))


def main():
    p = ArgumentParser(description=__doc__)
    for name in "xyz":
        p.add_argument(name, type=int, choices=(0, 1))
    p.add_argument("code")
    p.add_argument("--tables", action="store_true",
                   help="read code as a comma-separated list of eight-digit maps")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    code = "".join(map(compile_map, args.code.split(","))) if args.tables else args.code
    engine, states = replay(args.x, args.y, args.z, code, args.backend)
    print(engine, "initial state", states[0], "final state", states[-1])


if __name__ == "__main__":
    main()
