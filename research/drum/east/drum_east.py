"""A free eastern phase bit crosses the wake into the moving Tern pin."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.branches.branch import restore
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


STATES = (
    0xc7becc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0x2d12c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0x93ecc57c7c6bf39387db0318413f10950356bdad58da26c955d4c2a512b766059930b8fa54601c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
    0x3112c1cfbe952700a308ff27aa9530fe8da24cc8bbafcd8e50e5390958b89eed9546011c8c8c01c9cf231f95724bd73da5116472965ab74a06bd07447cb234ee449,
)
WEST = 0x20473bf71d534b1680f3696ca3559af18bcc389af9a62316027836bc2198b23645f1745286fc049e84356a650d907d091411581704edcd0eaf0e62ea0997b6152e964f96d218ee8764c0e4390cc011debfd6d198fb6fc685b8da5ea8e0d4ca7af7a45
CLOCK = 153202


@lru_cache(maxsize=16)
def stock(waits):
    tape = f"{WEST:0787b}"[::-1]
    suffix = f"{_evolve(CLOCK, 13):026b}"[::-1]
    for _ in range(5*waits):
        full = restore(13, tape + suffix, (0,))
        if int(full[len(tape):][::-1], 2) != CLOCK:
            raise AssertionError("bad western inverse")
        tape = full[:-7]
    return tape


def install(waits, state, left="0", right="0"):
    if waits < 0 or state not in range(4):
        raise ValueError("expected nonnegative waits and a state from 0 to 3")
    tape = stock(waits)
    return Row(tape + f"{STATES[state]:0524b}"[::-1], -12-len(tape), left, right)


def replay(waits, state, backend="auto", left="0", right="0", exhaustive=False):
    row = install(waits, state, left, right)
    clocks = [(65*i, -12-30*i, 524) for i in range(waits+1)]
    start, origin = 65*waits+153, 140-30*waits
    line = [(start+k, origin-k, 1) for k in range(394)]
    windows = clocks + line
    name, data = sample(row, windows, backend)
    for i, value in enumerate(data[:len(clocks)]):
        if int(value[::-1], 2) != STATES[(state+i) % 4]:
            raise AssertionError(("wake checkpoint", i))
    route = data[len(clocks):]
    bit = (state+waits) % 2
    if int(route[0]) != bit or int(route[-1]) != bit:
        raise AssertionError("incorrect launch or landing")
    other = install(waits, (state+1) % 4, left, right)
    _, opposite = sample(other, line, backend)
    if not all(a != b for a, b in zip(route, opposite)):
        raise AssertionError("inactive ray")
    trials = range(393) if exhaustive else (0, 1, 100, 196, 392)
    for k in trials:
        _, (changed,) = sample(row, [line[-1]], backend, flip=line[k][:2])
        if int(changed) != 1-bit:
            raise AssertionError(("lost one-cell change", k))
    return name, line[0][:2], line[-1][:2], bit, len(trials)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--waits", type=int, default=3)
    parser.add_argument("--state", type=int, choices=range(4), default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    print("backend, launch, landing, bit, independent interventions")
    print(replay(args.waits, args.state, args.backend, exhaustive=args.exhaustive))
