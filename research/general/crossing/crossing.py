"""Read a rewritten Rule 30 instruction with a second, moving register."""

import argparse
from dataclasses import dataclass
from itertools import product

from research.general.packets.relay import evolve, packed


@dataclass(frozen=True)
class Layout:
    """Lane zero is rightmost. Each input word names four directly set cells CAPQ."""

    words: tuple[str, ...]
    delay: int = 0

    def __post_init__(self):
        if self.delay < 0 or not self.words:
            raise ValueError("choose a nonnegative delay and at least one lane")
        if any(len(w) != 4 or set(w) - {"0", "1"} for w in self.words):
            raise ValueError("each lane needs four binary inputs CAPQ")

    @property
    def pitch(self):
        return 48 * self.delay + 36

    @property
    def turns(self):
        return 8 * self.delay + 4

    @property
    def arrival(self):
        return 4 * self.turns

    @property
    def left(self):
        return 5 - len(self.words) * self.pitch

    def start(self, lane):
        return -self.pitch * lane

    def origin(self, lane):
        return self.start(lane) - 6 * (self.turns + 1)

    def inputs(self, lane):
        j, s = self.origin(lane), self.start(lane)
        return j, j + 6, s, s + 4

    def seed(self):
        """Pack the finite interval [left, 4], with a blank exterior."""
        cells = ["0" if i % 4 == 3 else "1" for i in range(self.left, 5)]
        for lane, word in enumerate(self.words):
            for i, bit in zip(self.inputs(lane), word):
                cells[i - self.left] = bit
        return packed("".join(cells))

    def sample(self, state, first, count):
        """Sample y = first, ..., first+count-1, physical x = t+y."""
        if first < self.left or first + count > 5:
            raise ValueError("sample outside the retained strip")
        block = (state >> (first - self.left)) & ((1 << count) - 1)
        return format(block, f"0{count}b")[::-1]

    def return_time(self, max_power=20):
        """Find a short exact period when available, by evolving the actual strip."""
        state = initial = self.seed()
        tick = 0
        for i in range(max_power + 1):
            target = 1 << i
            state = evolve(state, target - tick)
            if state == initial:
                return target
            tick = target
        raise ValueError("no return within the search bound, use one pass or raise --max-power")


@dataclass(frozen=True)
class Sample:
    lane: int
    tick: int
    site: int
    kind: str
    raw: str


def replay(layout, flip=None, cycles=1, max_power=20):
    """Evolve an autonomous row. A diagnostic edit is (lane, source round).

    For an edit, only the selected lane is reported. The perturbation
    may affect smaller physical sites outside the lane under test.
    """
    if cycles < 1:
        raise ValueError("choose a positive number of cycles")
    if flip is not None and not (0 <= flip[0] < len(layout.words) and 0 <= flip[1] <= 2*layout.delay):
        raise ValueError("edit outside the lane or source rounds")
    if flip and cycles > 1:
        raise ValueError("a diagnostic edit applies to one pass")
    period = layout.return_time(max_power) if cycles > 1 else 0
    if cycles > 1 and period <= layout.arrival + 4:
        period *= (layout.arrival + 4) // period + 1
    state = layout.seed()
    lanes = [flip[0]] if flip else range(len(layout.words))
    for cycle in range(cycles):
        if cycle:
            state = evolve(state, period - layout.arrival - 4)
            assert state == layout.seed()
        for t in range(0, layout.arrival + 5, 4):
            tick = cycle*period + t
            if flip and t == 16*flip[1] + 4:
                state ^= 1 << (layout.origin(flip[0]) - layout.left)
            for lane in lanes:
                j = layout.origin(lane)
                if t < layout.arrival and t % 16 == 0:
                    yield Sample(lane, tick, tick + j, "source", layout.sample(state, j, 11))
                if t < layout.arrival and t % 16 == 4:
                    yield Sample(lane, tick, tick + j, "write", layout.sample(state, j, 5))
                head = layout.start(lane) - 6 * (t // 4)
                if t <= layout.arrival:
                    kind = "read" if t == layout.arrival else "walk"
                    yield Sample(lane, tick, tick + head - 6, kind, layout.sample(state, head - 6, 11))
                else:
                    yield Sample(lane, tick, tick + head, "result", layout.sample(state, head, 5))
            if t < layout.arrival + 4:
                state = evolve(state, 4)


def verify(layout, flip=None):
    """Compare every physical sample with the closed-form gate and walk."""
    for event in replay(layout, flip):
        c, a, p, q = map(int, layout.words[event.lane])
        k, t = event.tick // 4, event.tick
        edited = int(flip is not None and t >= 16*flip[1] + 4)
        mode = c ^ ((1 ^ a) & (t // 16 % 2)) ^ edited
        if event.kind == "source":
            target = f"{mode}01110{a}1101"
        elif event.kind == "write":
            target = f"{mode ^ (1 ^ a)}110{a}"
        elif event.kind == "walk":
            command = a if k == layout.turns - 1 else 1
            target = f"{command}01110{p}110{q ^ ((1 ^ p) & (k % 2))}"
        elif event.kind == "read":
            target = f"{mode}01110{p ^ (1 ^ a)}110{q}"
        else:
            target = f"{p ^ (1 ^ c) ^ edited}110{q ^ p ^ a}"
        if event.raw != target:
            raise AssertionError((event, target))


def verify_all(delay):
    for digits in product("01", repeat=4):
        layout = Layout(("".join(digits),), delay)
        verify(layout)
        for k in range(2*delay + 1):
            verify(layout, (0, k))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="*", help="four binary inputs CAPQ per lane")
    parser.add_argument("--delay", type=int, default=0, help="adds 32 ticks and two source rounds per unit")
    parser.add_argument("--flip", type=int, nargs=2, metavar=("LANE", "ROUND"), help="flip one computed output")
    parser.add_argument("--walk", action="store_true", help="include every receiver checkpoint")
    parser.add_argument("--cycles", type=int, default=1, help="replay multiple cycles if a short exact return is found")
    parser.add_argument("--max-power", type=int, default=20, help="limit the period search to this power of two")
    parser.add_argument("--verify", action="store_true", help="check all sixteen input words and every single-source edit")
    args = parser.parse_args()
    try:
        layout = Layout(tuple(args.words or ["1001"]), args.delay)
        if args.verify:
            verify_all(layout.delay)
        verify(layout, args.flip)
        print("lane     tick     site  event   cells")
        for event in replay(layout, args.flip, args.cycles, args.max_power):
            if event.kind != "walk" or args.walk:
                print(f"{event.lane:4} {event.tick:8} {event.site:8}  {event.kind:6}  {event.raw}")
    except ValueError as err:
        parser.error(str(err))
