"""Replay a recurring data-dependent path choice using direct Rule 30 updates."""
import argparse

from research.general.return_loops.reflect_loop import Compiler, command, ticks


class ForkCompiler(Compiler):
    def select(self, y):
        y = self.returning(y, 1)
        # X and Y pull 0 and 1 into the window. The other symbols take one tick.
        for op in reversed("YXX00X0X10aaa1X0Y1011"):
            if op in "XY":
                y = self.place(y, "0" if op == "X" else "1")
            else:
                y = self.emit(y, 1, int(op == "1"), int(op == "a"))
        return y

    def reset(self, y, radius):
        y = self.reverse(self.returning(y, radius))
        for _ in range(28+6*radius):
            assert y & 1
            y = self.emit(y >> 1, 10, 509, 0)
        return self.place(self.emit(self.place(y, "01"), 9, 342, 9), "11101")

    def fork(self, commands, radius, y):
        return self.program(commands, self.select(self.reset(y, radius)))

    def source(self, commands, radius):
        duration = sum(map(ticks, commands)) + 333 + 70*radius
        y = 0
        for _ in range((self.width+duration-1)//duration):
            y = self.fork(commands, radius, y)
        assert y == self.fork(commands, radius, y)
        return self.start_raw(y)


def replay(commands, radius, rounds, values):
    delay = sum(map(ticks, commands))
    duration = delay + 333 + 70*radius
    end = 30 + duration*rounds
    offset = end+20
    width = offset+11
    compiler = ForkCompiler(width)
    left = compiler.source(commands, radius)
    initial = int(format(left, f"0{compiler.width}b")[-width:][::-1], 2)
    for v in values:
        x = initial | (5128 + 16*v) << width
        assert x >> (offset+15) & 15 == v
        b = int(v != 15)
        trace = []
        for t in range(end+1):
            j = offset-t
            if t >= 30:
                phase = (t-30) % duration
                if phase == 0:
                    assert x >> (j+1) & 1 == b
                    if t == end:
                        break
                    for g, _ in commands:
                        if g != "hold":
                            b = int(not (g == "1" and b))
                if phase == delay:
                    assert x >> (j+1) & 1 == b
                if phase == delay+14:
                    word = x >> (j-6) & 4095
                    assert word == (3526 if b else 3671)
                    trace.append((t, b, "right" if b else "left", word))
                if phase == delay+16 and b:
                    assert x >> (j+2) & 1 == 0
                if phase == delay+24:
                    assert x >> (j-12) & 1 == 1-b
                    if b:
                        assert x >> (j+3) & 15 in (3, 5, 13)
                if delay+35 <= phase < delay+315+60*radius and (phase-delay-35) % 10 == 0:
                    i = (phase-delay-35)//10
                    assert x >> (j-19+i) & 1 == b
                if phase == duration-1:
                    b = 1-b
            x ^= (x >> 1) | (x >> 2)
        yield {"input": format(v, "04b"), "branches": trace, "final": b}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("commands", type=command, nargs="*")
    parser.add_argument("--radius", type=int, default=0)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--value", type=int, choices=range(16))
    args = parser.parse_args()
    if args.rounds < 1 or args.radius < 0:
        parser.error("use a positive round count and a nonnegative radius")
    inputs = range(16) if args.value is None else [args.value]
    for result in replay(args.commands, args.radius, args.rounds, inputs):
        print(result)
