"""Pass an unknown first matching address from period 17 into period 34."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_pair import slot
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge_proof import layers
from research.hidden_tile.follow.hidden_tile_follow_phase import CODE, effective, pair


def install(f, g, *, site=0, western="", left="0"):
    """The caller controls every cell west of site, independently of both inputs."""
    if len(binary(f)) != len(binary(g)):
        raise ValueError("one query bit per stored bit")
    data = "".join(slot(int(a), int(b)) for a, b in zip(f, g))
    plate = f"{layers()[17]:0764b}"[::-1]
    return Row(western+plate+data, site-len(western), left, slot(0, 0))


def replay(f, g, *, site=0, western="", left="0", backend="auto"):
    """Observe the first deviation of the effective pair, without finding k first."""
    x = install(f, g, site=site, western=western, left=left)
    width, target = CODE["low"]
    limit = 744+340*max(len(f)-1, 0)
    windows = [(t, site+t, width) for t in range(limit+1)]
    engine, samples = sample(x, windows, backend)
    for t, word in enumerate(samples):
        p = int(word[::-1], 2)
        if effective(p) != pair(22+t):
            if p != target:
                raise AssertionError(f"unexpected low code at tick {t}")
            return engine, t
    return engine, None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("f", help="first operand, address 0 first")
    parser.add_argument("g", help="second operand, address 0 first")
    args = parser.parse_args()
    name, t = replay(args.f, args.g)
    print(name, "first low pulse at ray 0", t)
