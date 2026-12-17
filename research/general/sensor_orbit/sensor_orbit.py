"""Listen to an evolving right-hand word and replay every detector tick."""
import argparse

from research.general.fork_loop.fork_loop import ForkCompiler
from research.general.packets.relay import packed


def flag(x):
    return int(x & 127 not in {19, 37, 51, 69, 83, 101, 115})


class SensorCompiler(ForkCompiler):
    def path(self, y, latch):
        for _ in range(32):
            y = self.emit(y >> 1, 10, 509, 0)
        y = self.place(self.emit(self.place(y, "1"), 7, 124, 3),
                       "1" + format(latch, "03b") + "01")
        y = self.select(y)
        return self.place(self.emit(y, 16, 52437, 13090), "011001010000")

    def load(self, y, latch):
        return self.emit(self.path(y, latch), 6, 31, 0)

    def left(self, latch):
        y = 0
        for _ in range((self.width+372)//373):
            y = self.load(y, latch)
        assert self.load(y, latch) == y
        return y


def replay(bits, rounds=20, latch=1):
    width = 373*rounds+380
    c = SensorCompiler(width)
    y = c.left(latch)
    prefix = int(format(y, f"0{c.width}b")[-width:][::-1], 2)
    pattern = c.path(y, latch)
    watch = int(format(pattern, f"0{c.width}b")[-380:][::-1], 2) | 1 << 380
    x = prefix | ((5 | packed(bits) << 4) << width)
    record, hits, expected, inputs = [], [], [], []
    for t in range(373*rounds):
        j = width-1-t
        if x >> (j-379) & ((1 << 381)-1) == watch:
            hits.append(t)
        phase = t % 373
        if phase == 0:
            word = x >> (j+1)
            q = flag(word)
            if latch and record and record[-1]:
                assert q
            inputs.append(word & 127)
            record.append(q)
            if q:
                expected.append(t+6)
        elif phase == 6:
            assert x >> (j+1) & 1 == q
        elif phase == 22:
            assert x >> (j-11) & 1 == 1-q
        elif phase == 36:
            assert x >> (j-18) & 4095 == (3671 if q else 3526)
        elif phase == 46:
            assert x >> (j-28) & 1 == latch
            assert x >> (j-24) & 1 == q
        elif 55 <= phase and phase % 10 == 5:
            i = (phase-55)//10
            assert x >> (j-31+i) & 1 == (q & latch)
        x ^= (x >> 1) | (x >> 2)
    assert hits == expected
    return {"input": bits, "latch": bool(latch), "words": inputs,
            "trace": "".join(map(str, record)), "hits": hits}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="0100100000101010001",
                        help="initial data at sites 5, 6, ... in that order")
    parser.add_argument("--rounds", type=int, default=20)
    parser.add_argument("--rescan", action="store_true", help="clear the register after each read")
    args = parser.parse_args()
    if not args.bits or set(args.bits)-set("01") or args.rounds <= 0:
        parser.error("use a nonempty binary string and a positive round count")
    print(replay(args.bits, args.rounds, int(not args.rescan)))
