"""A finite Rule 30 timer controls a delayed three-input XOR write."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from itertools import count, product

from research.bobbin.relay.bobbin_relay_rail_twenty_three_reset import cut, patch
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


def departure(k: int) -> int:
    """First raw primary mismatch on the continuous 46-tick check."""
    stop = cut(k)
    w = int(cone(patch(k, "0"), -5, stop), 2)
    index = stop+4
    mask = (1 << (index+1))-1
    past = deque(maxlen=46)
    for t in count():
        value = w >> index
        if t >= 46 and past[0] != value:
            return t
        past.append(value)
        # The right boundary of this preparation alternates 2 and 1.
        w = (w ^ (w << 1 | w << 2 | (1 if t % 2 else 3))) & mask


def cropped(n: int, end: int) -> str:
    """Take only the eastern cells needed for the next 92n updates."""
    if not 0 < 92*n <= end:
        raise ValueError("positive delay and sufficient carrier required")
    bits = cone(patch(4*n, "0"), -4, 2*end-4)
    w = int(bits, 2)
    mask = (1 << len(bits))-1
    for _ in range(end-92*n):
        w = (w ^ (w << 1 | w << 2)) & mask
    return f"{w:0{len(bits)}b}"[:184*n]


def blank(east: str, enable: int) -> tuple[int, int]:
    """Two fixed calibration runs with both data inputs low."""
    w = int(str(enable)+east, 2)
    mask = (1 << (len(east)+3))-1
    for _ in range(len(east)//2):
        w = (w ^ (w << 1 | w << 2)) & mask
    w >>= len(east)+1
    return w & 1, w >> 1


@dataclass(frozen=True)
class Timer:
    delay: int
    end: int
    east: str
    data_sign: int
    target_sign: int

    def load(self, enable: int, data: int, target: int) -> Row:
        """The first three cells are the only input-dependent part."""
        if any(v not in (0, 1) for v in (enable, data, target)):
            raise ValueError("three bits required")
        pins = f"{target ^ self.target_sign}{data ^ self.data_sign}{enable}"
        return Row(pins+self.east, -7)


def prepare(n: int) -> Timer:
    if n < 1:
        raise ValueError("positive delay required")
    end = departure(4*n)
    east = cropped(n, end)
    _, q0 = blank(east, 0)
    p, q1 = blank(east, 1)
    v = 1 ^ q0
    return Timer(n, end, east, v ^ q1 ^ p, v)


def replay(timer: Timer, backend="auto"):
    """Replay the crop and all eight finite inputs on physical rows."""
    n = timer.delay
    last = 92*n
    origin = timer.end-last
    queries = [(t, t-5, 1) for t in range(timer.end+1)]
    queries.insert(origin+1, (origin, origin-4, 2*last))
    engine, source = sample(patch(4*n, "0"), queries, backend)
    if source.pop(origin+1) != timer.east:
        raise AssertionError("wrong eastern patch")
    hits = [t for t in range(46, timer.end+1) if source[t] != source[t-46]]
    if hits != [timer.end]:
        raise AssertionError("wrong first carrier change")

    runs = {}
    for s, a, b in product(range(2), repeat=3):
        row = timer.load(s, a, b)
        windows = ((t, t-7, 3) for t in range(last+2))
        name, cells = sample(row, windows, backend)
        if name != engine:
            raise AssertionError("backend changed")
        if any(cells[t][2] != cells[t-46][2] for t in range(46, last)):
            raise AssertionError("early failure of the 46-tick repetition")
        if cells[last][2] == cells[last-46][2]:
            raise AssertionError("missing release")
        if any(int(cells[t][2]) != s for t in range(0, last, 92)):
            raise AssertionError("wrong enable before release")
        if int(cells[last][2]) == s:
            raise AssertionError("enable did not change")
        for t, (u, v) in enumerate(zip(cells, cells[1:])):
            if int(v[0]) != (int(u[0]) ^ (int(u[1]) | int(u[2]))):
                raise AssertionError(f"unexplained write at {t+1}")
        if int(cells[last+1][0]) != b ^ (s & a):
            raise AssertionError("incorrect controlled write")
        runs[s, a, b] = cells

    for b in range(2):
        for s in range(2):
            x, y = runs[s, 0, b], runs[s, 1, b]
            if any(x[t][0] != y[t][0] for t in range(0, last+1, 92)):
                raise AssertionError("the data reached the target at a boundary")
            if s and any(x[t+1][0] != y[t+1][0] for t in range(0, last, 92)):
                raise AssertionError("early enabled response")
    return engine, runs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("delay", type=int, nargs="?", default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    timer = prepare(args.delay)
    engine, runs = replay(timer, args.backend)
    t = 92*args.delay
    print(f"{engine}  carrier turn {timer.end}  width {len(timer.east)+3}  "
          f"input signs {timer.data_sign},{timer.target_sign}")
    print(f"First mismatch at tick {t}, site {t-5}. Output at tick {t+1}, site {t-6}.")
    for (s, a, b), cells in runs.items():
        print(f"{s}{a}{b}  initial {cells[0]}  gate {cells[t]}  result {cells[t+1][0]}")


if __name__ == "__main__":
    main()
