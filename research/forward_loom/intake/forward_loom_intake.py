"""Raw Rule 30 transfer from Bend into the first commands of an Ivy station."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from subprocess import run

from research.general.branches.branch import INVERSE_EXE, restore
from research.forward_loom.bend.forward_loom_bend import WEST, install as launch
from research.general.orbits.orbits import cone, sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

# Low bit at the left. The two receivers differ only at bit 18.
RECEIVERS = (0x340DF5, 0x300DF5)
PACKETS = (78, 238, 26, 178)
ROUTED = (78, 238, 50, 178)
COMMANDS = (136046, 140453, 136046, 140453, 495631,
            140453, 455382, 140453, 140453, 140453)
ORIGIN = 16876
DEFAULT_TAIL = "0010111" * 8


def _word(value, width):
    return f"{value:0{width}b}"[::-1]


def _under(target, ticks, bars, backend):
    """Rewind a finite western suffix under a sequence of proven guard pairs."""
    if not target:
        return ""
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return restore(ticks, target, bars)
    border = "".join(map(str, bars))
    result = run([INVERSE_EXE, backend], input=f"{ticks}\n{border}\n{target}\n",
                 capture_output=True, text=True, check=True)
    actual, bits = result.stdout.splitlines()
    if len(bits) != len(target) or backend not in ("auto", actual):
        raise AssertionError("invalid inverse strip")
    return bits


def _dense(ops, tail, backend):
    """A finite prefix of the western command tape and its requested continuation."""
    high = 0
    for op in ops:
        high = _evolve((high << 19) | op, 13)
    return _under(tail+_word(high, 19*len(ops)), 13*len(ops), (0,), backend)


@lru_cache(maxsize=32)
def lower(n, old, tail, backend):
    """All western material is independent of the incoming bit."""
    tape = _dense(COMMANDS, tail, backend)
    bars = tuple((0x399999 >> (2*t)) & 3 for t in range(11))
    p = _under(tape, 11, bars, backend) + _word(RECEIVERS[old], 23)
    for width, header in ((6, 0x358A), (10, 0xC5E48CB)):
        guard = tuple(_evolve(header, t) & 3 for t in range(width))
        p = _under(p, width, guard, backend)
    wall = WEST[::-1]
    clock = tuple(int(wall[(j := (15*t-17) % 85)]) + 2*int(wall[(j+1) % 85])
                  for t in range(17))
    return _under(p, 68*(n+2)+9, clock, backend), tape


def install(n, old, switch, tail=DEFAULT_TAIL, backend="auto"):
    """Site 0 is the detector column of the full construction.

    This finite replay installs through the first ten Ivy commands. A freely
    chosen test suffix replaces the later commands, so the infinite alarm
    theorem does not apply to this truncated board.
    """
    if old not in (0, 1):
        raise ValueError("the stored bit must be binary")
    row = launch(n, switch)
    lo = -68*(n+2)-33
    prefix, _ = lower(n, old, binary(tail), backend)
    return Row(prefix+cone(row, lo, row.start)+row.data, ORIGIN+lo-len(prefix),
               right=row.right)


@dataclass(frozen=True)
class Result:
    backend: str
    start: int
    received: int
    packet: str
    routed: str
    controls: tuple


def replay(n, old, switch, backend="auto", *, tail=DEFAULT_TAIL, controls=False):
    row = install(n, old, switch, tail, backend)
    _, tape = lower(n, old, tail, backend)
    t = 68*(n+2)+9
    u = t+27
    windows = [(t, 16876, 1), (t+6, 16872, 1), (t+10, 16876, 1), (t+10, 16872, 1),
               (t+16, 16863, 1), (t+16, 16868, 1), (t+20, 16872, 1),
               (u, 16856-len(tape), len(tape)+8)]
    windows += [(u+13*k, 16856-6*k-19, 19) for k in range(10)]
    windows += [(u+130, 16796-len(tail), len(tail)+8)]
    actual, bits = sample(row, windows, backend)
    assert "".join(bits[:7]) == str(1-switch)*3+str(switch)+str(1-old)+str(switch)*2
    assert bits[8:18] == [_word(c, 19) for c in COMMANDS]

    def check(index, packet, routed):
        assert packet == tape+_word(PACKETS[index], 8)
        assert routed == tail+_word(ROUTED[index], 8)

    check(2*old+switch, bits[7], bits[-1])
    tests = []
    if controls:
        # Separate diagnostic orbits. In each, both the queue and its first
        # map must be correct, with the entire prescribed suffix recovered.
        for delay, site in ((0, 16876), (10, 16872), (16, 16868), (16, 16863)):
            _, (seen, packet, routed) = sample(
                row, [windows[k] for k in (6, 7, -1)], backend, flip=(t+delay, site))
            changed = int(site != 16863)
            assert int(seen) == switch ^ changed
            i = (2*old+switch) ^ (1 if changed else 2)
            check(i, packet, routed)
            tests.append((t+delay, site, packet[-4]+packet[-1]))
    return Result(actual, u, int(bits[5]), bits[7][-8:], bits[-1][-8:], tuple(tests))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=3)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--tail", default=DEFAULT_TAIL)
    args = parser.parse_args()
    for q in (0, 1):
        for b in (0, 1):
            print("Old", q, "switch", b, replay(args.n, q, b, args.backend,
                  tail=args.tail, controls=args.controls))
