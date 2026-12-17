"""One stationary pair per Guard challenge on the compact panel."""
from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import Board
from research.copper_guard.overview.copper_guard import FLAG, PACKETS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def knock(pairs):
    for i, pair in enumerate(pairs):
        if pair[1] == "1":
            return i, pairs[i+1][0] == pairs[i+2][0] == "1"
    raise ValueError("no right contact in sample")


def replay(j, backend="auto"):
    panel = Board(0)
    distance = panel.distance(j+1)-2
    offset = -2-distance//2
    results = []
    for word in ("", *PACKETS):
        start = 1+panel.P*(launch(j, word)+(1609 << j))
        site = start+offset
        windows = [(start+i, site, 2) for i in range(distance//2+2)]
        mode, pairs = sample(Row("11"), windows, backend)
        tick, high = knock(pairs)
        if high != (word == FLAG):
            raise AssertionError("wrong trial answer")
        results.append((word, start, site, tick, pairs))
    return mode, distance, results


if __name__ == "__main__":
    for j in (0, 1):
        mode, distance, rows = replay(j)
        print(mode, "distance", distance)
        for word, start, site, tick, pairs in rows:
            print(word or "empty", start, site, tick, " ".join(pairs))
