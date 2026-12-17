"""Recognize intact, nicked and completely erased flags from two columns."""

from functools import lru_cache

from research.general.orbits.orbits import cone
from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import probes

PRIMARY = -884
SECONDARY = -871
SYNC = (0, 19, 424, 515, 617, 1017, 1418, 1819, 2219)


@lru_cache(maxsize=16)
def offsets(m=5):
    """All high samples used to locate the launch without a turn counter."""
    return SYNC + tuple(2109+j for j in probes(m))


def clock(primary, m=5):
    """All complete clock matches on the −884 column."""
    highs = offsets(m)
    return tuple(t for t in range(len(primary)-highs[-1])
                 if primary[t] == "1" and all(primary[t+j] == "1" for j in highs[1:]))


def classify(primary, secondary, m=5):
    """Classify every complete report from raw columns −884 and −871.

    The return value is a tuple of (start, status) pairs. A completely
    erased genuine packet has status 'blank'. Ordinary launches are absent.
    """
    result = []
    for t in clock(primary, m):
        if t+2075 >= len(secondary):
            break
        if primary[t+2104] == "0":
            result.append((t, "nick"))
        elif secondary[t+2075] == "0":
            status = "pass" if primary[t+2115] == "1" else "blank"
            result.append((t, status))
    return tuple(result)


def detect(primary, secondary, m=5):
    """All authentic transmission starts, independent of loss status."""
    return tuple(t for t, _ in classify(primary, secondary, m))


def columns(row, period, steps, *, nick=(), blank=(), m=5):
    """Run an exact cone and sample both columns at every physical tick.

    The primary and secondary arrays include enough following data to
    test every candidate start in the requested visits. Faults outside
    that range are absent. The input must include the needed continuation.
    """
    nick, blank = frozenset(nick), frozenset(blank)
    if steps < 1 or period <= 2066 or nick & blank or any(
            n not in range(steps) for n in nick | blank):
        raise ValueError("invalid visit horizon or fault schedule")
    end = period*steps+offsets(m)[-1]
    lower = PRIMARY-end
    # Include the rightmost edit as well as the entire observed cone.
    z = int(cone(row, lower, SECONDARY+end+1)[::-1], 2)
    primary, secondary = bytearray(end), bytearray(end)
    for t in range(end):
        base = -lower-t
        n, r = divmod(t, period)
        if r == 2066:
            if n in nick:
                z &= ~(1 << (base-876))
            elif n in blank:
                z &= ~(3 << (base-876))
        primary[t] = 48 + (z >> (base+PRIMARY) & 1)
        secondary[t] = 48 + (z >> (base+SECONDARY) & 1)
        z ^= (z >> 1) | (z >> 2)
    return primary.decode("ascii"), secondary.decode("ascii")


def replay(seed="1", steps=6, *, nick=(), blank=(), right="0", backend="auto"):
    """Observe a Guardian source and verify every report against four-pop steps."""
    from research.tag_relay_apex.guardian.tag_relay_apex_guardian import INITIAL, PERIOD, board
    from research.tag_relay_apex.siren.tag_relay_apex_siren import source_step

    nick, blank = tuple(nick), tuple(blank)
    row = board(INITIAL[seed], steps+1, "10110", right=right, backend=backend)
    primary, secondary = columns(row, PERIOD, steps, nick=nick, blank=blank)
    result = classify(primary, secondary)
    bits = "".join(b+"000" for b in seed)
    expected = []
    for n in range(steps):
        if bits.startswith("0110"):
            status = "blank" if n in blank else "nick" if n in nick else "pass"
            expected.append((PERIOD*n, status))
        bits, _ = source_step(bits, n)
    if tuple(expected) != result or clock(primary) != tuple(PERIOD*n for n in range(steps)):
        raise AssertionError(("wrong timing or classification", result, expected))
    return result


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", choices=("1", "10", "0", ""), nargs="?", default="1")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--blank", nargs="*", type=int, default=[])
    parser.add_argument("--nick", nargs="*", type=int, default=[])
    args = parser.parse_args()
    print("All authentic starts", replay(args.seed, args.steps, nick=args.nick, blank=args.blank))
