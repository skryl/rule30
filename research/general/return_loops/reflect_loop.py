"""Replay a cyclic list of round trips or a finite list with a stationary alarm."""
import argparse

from research.general.packets.relay import packed
from research.general.trit_latch.trit_latch import previous, temporal_columns


def command(text):
    gate, _, radius = text.partition("/")
    if gate not in {"hold", *map(str, range(8))}:
        raise argparse.ArgumentTypeError("gate must be hold or a field from 0 through 7")
    r = int(radius or 0)
    if r < 0:
        raise argparse.ArgumentTypeError("negative radius")
    return gate, r


def ticks(cmd):
    gate, r = cmd
    return (179 if gate == "hold" else 177) + 70*r


class Compiler:
    """Nearest site at bit zero. All operations truncate at a common width."""

    def __init__(self, width):
        self.size = (width + 7)//8
        self.width = 8*self.size
        self.mask = (1 << self.width) - 1

    def emit(self, y, count, control, response):
        for t in reversed(range(count)):
            state = (control >> t & 1) + 2*(response >> t & 1)
            raw = previous(y.to_bytes(self.size, "little"), state)
            y = (2*int.from_bytes(raw, "little") + (state & 1)) & self.mask
        return y

    def place(self, y, bits):
        return ((y << len(bits)) | packed(bits)) & self.mask

    def returning(self, y, count):
        for _ in range(count):
            y = self.place(self.emit(y, 10, 817, 142), "111100")
        return y

    def reverse(self, y):
        y = self.place(self.emit(y, 14, 12375, 8080), "00111010")
        return self.emit(y, 6, 29, 0)

    def start_raw(self, y):
        return self.emit(self.place(self.reverse(y), "01"), 10, 700, 0)

    def instruction(self, cmd, y):
        gate, r = cmd
        y = self.reverse(self.returning(y, r))
        for _ in range(15+6*r):
            assert y & 1
            y = self.emit(y >> 1, 10, 509, 0)
        if gate == "hold":
            return self.place(self.emit(self.place(y, "01"), 9, 342, 9), "11101")
        return self.place(self.emit(self.place(y, "1"), 7, 124, 3),
                          "1" + format(int(gate), "03b") + "01")

    def program(self, commands, y):
        for cmd in reversed(commands):
            y = self.instruction(cmd, y)
        return y

    def loop(self, commands):
        duration = sum(map(ticks, commands))
        y = 0
        for _ in range((self.width+duration-1)//duration):
            y = self.program(commands, y)
        assert self.program(commands, y) == y
        return self.reverse(y)

    def finite(self, commands, m):
        first, period = temporal_columns()
        y = packed((first + period * (1 + self.width // 816))[:self.width])
        return self.start_raw(self.program(commands, self.returning(y, m)))


def run(commands, repeat=3, raw=None):
    """Check every moving sample, as well as every stationary detector tick if used."""
    if raw is None:
        j = 0
        t0 = 20
        stream = commands * repeat
        end = 20 + sum(map(ticks, stream))
        inputs = range(2)
    else:
        stream = commands
        t0 = 30
        h = 30 + sum(map(ticks, stream))
        m = 3*h + 19
        j = 6*m
        finish = h + 10*m
        end = finish + 51
        inputs = [raw]
    offset = end + 14
    first_right = offset + j + (9 if raw is None else 11)
    comp = Compiler(first_right)
    control = comp.loop(commands) if raw is None else comp.finite(commands, m)
    initial = int(format(control, f"0{comp.width}b")[-first_right:][::-1], 2)
    pattern = packed("1100110000101011")
    results = []
    for v in inputs:
        word = 4521+4*v if raw is None else 5128+16*v
        x = initial | (word << first_right)
        b = v if raw is None else int(v != 15)
        schedule = {t0: [(j+1, b)]}
        t = t0
        checkpoints = [(t, b)]
        for gate, r in stream:
            if gate == "hold":
                b_out = 1-b
                delay = 9
            else:
                for i in range(3):
                    schedule.setdefault(t, []).append((j-3+i, int(gate) >> i & 1))
                b_out = b*int(gate == "1")
                delay = 7
            k = 15 + 6*r
            for i in range(k):
                schedule.setdefault(t+delay+10*i+2, []).append((j-6+i, b_out))
            b = 1-b_out
            for i in range(r+1):
                schedule.setdefault(t+delay+10*k+20+10*i, []).append((j+6*(r-i)+1, b))
            t += ticks((gate, r))
            checkpoints.append((t, b))
        hits = []
        for t in range(end+1):
            for site, expected in schedule.get(t, ()):
                assert (x >> (offset-t+site) & 1) == expected, (t, site, expected)
            if raw is not None and x >> (offset-t-14) & 65535 == pattern:
                hits.append(t)
            x ^= (x >> 1) | (x >> 2)
        result = {"input": v, "checkpoints": checkpoints}
        if raw is not None:
            assert hits == (list(range(finish, end+1, 17)) if b else [])
            result["alarm"] = hits
        results.append(result)
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("commands", nargs="*", type=command, help="hold or 0..7, optionally /radius")
    p.add_argument("--repeat", type=int, default=3, help="cycles to check in the infinite mode")
    p.add_argument("--raw", type=int, choices=range(16),
                   help="finite mode, four input bits in low-to-high order")
    args = p.parse_args()
    if args.raw is None and (not args.commands or args.repeat < 1):
        p.error("cyclic mode needs a command and a positive number of repetitions")
    for result in run(args.commands, args.repeat, args.raw):
        print(result)


if __name__ == "__main__":
    main()
