"""Two neighboring bits, a computed speed choice and a fixed detector."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import MINUS, PULSE
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row

MARKER = f"{(MINUS << 1) % (1 << 557):0557b}"


@cache
def phases():
    """One period of the uniform 713-ray field, indexed from east to west."""
    v = MINUS
    out = []
    for q in reversed(PULSE):
        out.append(v)
        border = (0, 1, 3)[int(q)]
        v = (v ^ ((v << 1) | (v << 2) | border)) % (1 << 713)
    if v != MINUS:
        raise AssertionError("idle phase did not close")
    return tuple(out)


def origin(scale):
    if scale < 1:
        raise ValueError("positive integer scale required")
    return 44254*scale


def install(a, b, scale=1):
    """Only the two input bits interrupt the common idle field."""
    base = origin(scale)
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    word = phases()[3]

    def cell(i):
        return str((word >> ((-43-i) % 713)) & 1)

    left = "".join(cell(19-i) for i in range(713))
    right = "".join(cell(22+i) for i in range(713))
    return Row(f"{int(a)}{int(b)}", base+20, left, right)


@dataclass(frozen=True)
class Result:
    engine: str
    conjunction: int
    speed: int
    first: int | None


def watch(row, through, backend="auto", flip=None):
    """Find the first full 557-cell word without supplying its expected date.

    A shorter necessary suffix safely rules out preceding ticks. If the first
    suffix turns out to be incomplete, test the remaining interval directly.
    """
    engine, hit = first(row, MARKER[-32:], through, backend, site=-31, flip=flip)
    if hit is None:
        return engine, None
    _, (value,) = sample(row, [(hit, -556, 557)], backend, flip=flip)
    if value == MARKER:
        return engine, hit
    for start in range(hit+1, through+1, 2048):
        windows = [(t, -556, 557) for t in range(start, min(start+2048, through+1))]
        _, results = sample(row, windows, backend, flip=flip)
        if MARKER in results:
            return engine, start+results.index(MARKER)
    return engine, None


def replay(a, b, scale=1, *, flip=False, backend="auto"):
    """Observe the raw AND and optionally change it after tick 27."""
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying this installation")
    if flip and not (a or b):
        raise ValueError("the speed diagnostic requires an active input")
    row = install(a, b, scale)
    base = origin(scale)
    edit = (27, base+18) if flip else None
    _, (contact, code) = sample(row, [(27, base+18, 1), (47, base+6, 1)], backend, flip=edit)
    engine, hit = watch(row, 42+111180*scale, backend, flip=edit)
    return Result(engine, int(contact), int(code), hit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, choices=(0, 1))
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--flip", action="store_true", help="diagnostic edit to the computed AND")
    args = parser.parse_args()
    print(replay(args.a, args.b, args.scale, flip=args.flip))
