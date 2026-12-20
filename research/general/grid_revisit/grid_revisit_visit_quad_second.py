"""Drive a second physical gate through a generated pulse delay alone."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import command
from research.general.grid_revisit import grid_revisit_visit_quad as quad
from research.general.grid_revisit import grid_revisit_visit_quad_pulse as pulse
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.orbits.orbits import sample

EMIT = pulse.DATE+46


def stock(u, p, q):
    """The 42-cell operand and fixed hold stage, independent of the first gate."""
    if u < 1:
        raise ValueError("choose a positive pulse gap")
    raw = quad.install(2, p, q, 1, 0).data[::-1]
    mounted = pulse.unscan(Q[:8], raw)
    short = pulse._field("0000")+pulse.unscan(Q, mounted)
    held = command(0, 0, ".")+pulse.unscan(Q*45, short)
    return pulse._field("0100100000")*u+pulse.unscan(Q*(8*u), held)


def install(u, b, c, h, p, q):
    return pulse.deck(b, c, h, stock(u, p, q), kind="switch")


def boundary(u):
    return pulse.PORT + 192 + 152*u + 800 + 56


def time(u):
    return pulse.DATE + 144 + 96*u + 540 + 12


@dataclass(frozen=True)
class Report:
    y: int
    pulses: int
    marker: int
    register: str
    reread: int
    result: int


def replay(u=4, b=1, c=0, h=1, p=1, q=0, *, flip=False, backend="auto"):
    """Read actual pulses up to the terminal marker, and the fresh register cells.

    If flip is set, invert the generated cell Y after its sample. The
    initial row and every other site are exactly the same.
    """
    row = install(u, b, c, h, p, q)
    n, t = boundary(u), time(u)
    rays = [(EMIT, EMIT-pulse.PORT-39, 1),
            (t+8, t+8-n-41, 4), (t+53, t+53-n-37, 1), (t+54, t+54-n-39, 1)]
    windows = [(t+k, t+k-n+1, 2) for k in range(12*(2+u)+12)]
    tagged = sorted(enumerate(rays+windows), key=lambda pair: pair[1][0])
    change = rays[0][:2] if flip else None
    engine, values = sample(row, [w for _, w in tagged], backend, flip=change)
    words = [""]*len(values)
    for (i, _), v in zip(tagged, values):
        words[i] = v
    trace = "".join(str(min(2, int(w, 2))) for w in words[4:])
    pulses = 0
    while trace.startswith(Q, 12*pulses):
        pulses += 1
    marker = [i for i, prefix in enumerate(pulse.TRACES) if trace.startswith(prefix, 12*pulses)]
    if len(marker) != 1:
        raise RuntimeError("no standard terminal marker at the second boundary")
    return engine, Report(int(words[0]), pulses, marker[0], words[1][::-1],
                          int(words[2]), int(words[3]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", default="10110", metavar="BCHPQ")
    parser.add_argument("--gap", type=int, default=4)
    parser.add_argument("--flip-y", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(args.input) != 5 or set(args.input)-{"0", "1"}:
        parser.error("expected five binary inputs BCHPQ")
    engine, out = replay(args.gap, *map(int, args.input), flip=args.flip_y, backend=args.backend)
    print("runner", engine)
    print("generated Y", out.y, "at tick", EMIT, "edited" if args.flip_y else "unchanged")
    print("pulses", out.pulses, "terminal marker", out.marker, "new register", out.register)
    print("reread", out.reread, "at tick", time(args.gap)+53)
    print("result", out.result, "at tick", time(args.gap)+54)


if __name__ == "__main__":
    main()
