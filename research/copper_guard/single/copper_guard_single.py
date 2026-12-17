"""First high and five more ticks at one site of a qualified Guard trial."""
from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import Board
from research.copper_guard.overview.copper_guard import FLAG, PACKETS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def single(bits):
    f = bits.index("1")
    if len(bits) < f+6:
        raise ValueError("incomplete six-bit trial")
    return f, bits[f:f+6] in ("110010", "110111")


def replay(j, backend="auto"):
    panel = Board(0)
    d = panel.distance(j+1)-2
    f = d//2-2
    results = []
    for packet in ("", *PACKETS):
        start = 1+panel.P*(launch(j, packet)+(1609 << j))
        site = start-2-f
        windows = [(start+i, site, 1) for i in range(f+6)]
        mode, cells = sample(Row("11"), windows, backend)
        bits = "".join(cells)
        if single(bits) != (f, packet == FLAG):
            raise AssertionError("wrong six-bit trial")
        results.append((packet, start, site, bits))
    return mode, d, results


if __name__ == "__main__":
    for j in range(4):
        mode, d, rows = replay(j)
        print(mode, "distance", d)
        for word, start, site, bits in rows:
            print(word or "empty", start, site, bits)
