"""Check the speed bound and replay every site of a periodic passive scan."""
from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_reset import patch
from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_sparse import CYCLE
from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import phases
from research.general.orbits.orbits import sample


def travel() -> list[int]:
    """Worst-case loss of protected rays in 246 ticks, by start label."""
    cycle = tuple(phases())
    reached = []
    for phase in range(46):
        d = 0
        for r in range(246):
            if d > 367:
                raise AssertionError("left the known part of the tile")
            high = cycle[(phase+r) % 46] >> (4+d) & 1
            d += 2-high
        reached.append(d)
    return reached


def path(start: int, m: int) -> int:
    """Site m ticks from launch. The schedule is periodic up to translation."""
    if start < 0 or m < 0:
        raise ValueError("negative tick")
    i, r = divmod(m, 230)
    return start-5-142*i + min(2, r) - min(144, max(0, r-2))


def scan(data: str, start: int, count: int, backend="auto"):
    """Use no arrivals to steer. Check all sampled bits on independent cones."""
    if count < 1:
        raise ValueError("expected a positive count")
    row = patch(0, data)
    length = 230*(count-1)+3
    sites = [path(start, r) for r in range(length)]
    queries = [(start+r, j, 1) for r, j in enumerate(sites)]
    engine, raw = sample(row, queries, backend)
    words = ["".join(raw[230*i:230*i+3]) for i in range(count)]
    direct = [(start+230*i+v, start-5-142*i+v, 1)
              for i in range(count) for v in (0, 1, 2)]
    if sample(row, direct, backend)[1] != list("".join(words)):
        raise AssertionError("path missed a ray")
    for i, w in enumerate(words):
        if start+2 <= 19*i:
            digit = int(data[i]) if i < len(data) else 0
            expected = "".join(str(digit ^ int(CYCLE[(start+j) % 46])) for j in range(3))
            if w != expected:
                raise AssertionError(f"nominal mismatch at tile {i}")
    return engine, words


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="10010001101")
    parser.add_argument("--start", type=int, default=350)
    parser.add_argument("--count", type=int, default=24)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, words = scan(args.data, args.start, args.count, args.backend)
    print(f"246 ticks, maximum loss {max(travel())} rays")
    print(f"{engine}, {230*(len(words)-1)+3} positions, guaranteed intact from tile {(args.start+20)//19}")
    print(*words)


if __name__ == "__main__":
    main()
