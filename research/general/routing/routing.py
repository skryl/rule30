"""Compile selectable reversible packet operations into finite Rule 30 rows."""
from collections import deque
from dataclasses import dataclass
from functools import lru_cache, reduce
import argparse

from research.general.rule30.rule30 import Row, binary


def advance(word, ticks):
    """Return the unpadded inner cone after the given number of ticks."""
    width = len(binary(word))-2*ticks
    if width <= 0:
        raise ValueError("empty light cone")
    state = int(word, 2)
    for _ in range(ticks):
        state = (state >> 2) ^ ((state >> 1) | state)
    return format(state & ((1 << width)-1), f"0{width}b")


@dataclass(frozen=True)
class Command:
    ticks: int
    prefix: str
    image: str

    @property
    def shift(self):
        return self.ticks-len(self.prefix)

    @property
    def reach(self):
        return 2*self.ticks-len(self.prefix)


@dataclass(frozen=True)
class Processor:
    words: tuple[str, ...]
    commands: tuple[Command, ...]

    def verify(self):
        """Check all packet transitions and the operand independence of every prefix bit."""
        width = len(self.words[0])
        assert len(set(self.words)) == len(self.words)
        assert all(len(binary(w)) == width for w in self.words)
        for cmd in self.commands:
            assert sorted(map(int, cmd.image)) == list(range(len(self.words)))
            d = cmd.reach
            assert 0 < d <= len(cmd.prefix)
            inputs = set()
            for label, word in enumerate(self.words):
                for right in range(1 << d):
                    data = word+format(right, f"0{d}b")
                    output = advance(cmd.prefix+data, cmd.ticks)
                    assert output == self.words[int(cmd.image[label])]
                    inputs.add(data[:d])
            # Only the d outputs immediately left of the packet can depend
            # on data. Test every possible d-bit extension to the left.
            found = set()
            for x in range(1 << d):
                left = format(x, f"0{d}b")+cmd.prefix
                results = {advance(left+data, cmd.ticks) for data in inputs}
                assert len(results) == 1
                found |= results
            assert len(found) == 1 << d

    def prepend(self, cmd, desired):
        # The mask proof allows a fixed packet on the right. The leftmost
        # variable of any Rule 30 cone enters the output by XOR.
        history = cmd.prefix+(self.words[0]+"0"*cmd.reach)[:cmd.reach]
        result = []
        for target in reversed(desired):
            cell = str(int(target) ^ int(advance("0"+history, cmd.ticks)))
            result.append(cell)
            history = cell+history[:-1]
        return "".join(reversed(result))+cmd.prefix

    @lru_cache(maxsize=256)
    def compile(self, code):
        return reduce(lambda word, op: self.prepend(self.commands[int(op)], word),
                      reversed(binary(code)), "")

    def seed(self, code, state=0, left="0", right="0"):
        prefix = self.compile(code)
        return Row(prefix+self.words[state], -len(prefix), left, right)

    def replay(self, code, state=0, left="0", right="0"):
        """Observe one initial row at every scheduled time on its exact light cone."""
        initial = self.seed(code, state, left, right)
        schedule = [(0, 0, state)]
        for op in code:
            cmd = self.commands[int(op)]
            tick, site, state = schedule[-1]
            schedule.append((tick+cmd.ticks, site+cmd.shift, int(cmd.image[state])))
        lo = min(site for _,site,_ in schedule)
        width = len(self.words[0])
        hi = width-1+max(site for _,site,_ in schedule)
        # The rightmost bit is at the largest site, so a right shift
        # implements one spatial shift to the right in this integer.
        end = schedule[-1][0]
        row = int("".join(str(initial[x]) for x in range(lo-end, hi+end+1)), 2)
        t = 0
        for tick, site, expected in schedule:
            while t < tick:
                row = (row >> 2) ^ ((row >> 1) | row)
                t += 1
            offset = hi+end-t-site-(width-1)
            word = format((row >> offset) & ((1 << width)-1), f"0{width}b")
            if word != self.words[expected]:
                raise AssertionError((tick, site, word, expected))
            yield tick, site, word, expected

    def programs(self):
        """Shortest words for every reachable state transformation."""
        identity = "".join(map(str, range(len(self.words))))
        best = {identity: ""}
        todo = deque([identity])
        while todo:
            perm = todo.popleft()
            for i, cmd in enumerate(self.commands):
                dest = "".join(cmd.image[int(x)] for x in perm)
                if dest not in best:
                    best[dest] = best[perm]+str(i)
                    todo.append(dest)
        return best


A7 = Processor(("001100","001101","011100","011111","110001","110011","110101"), (
    Command(12, "11110101000011001", "6510234"),
    Command(4, "110111", "1023546"),
))
S6 = Processor(("000010","000101","000111","001011","011110","111010"), (
    Command(11, "0111101101001000", "021345"),
    Command(11, "00000001000000000", "302451"),
))
C8 = Processor(("000101","001011","001110","010000","101100","101101","111001","111011"), (
    Command(12, "111110010000011100", "01234576"),
    Command(4, "000100", "02134576"),
))
TRIPLE = Processor(("0100010","0100101","0101110","0101011",
                    "1000110","1000001","1001100","1001101"), (
    Command(15, "0011110110111100110010", "10236475"),
    Command(11, "0001000011010100", "54761032"),
))
PROCESSORS = {"triple": TRIPLE, "A7": A7, "S6": S6, "C8": C8}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("processor", choices=PROCESSORS, default="triple", nargs="?")
    parser.add_argument("code", default="0100110101", nargs="?")
    parser.add_argument("--state", type=int, default=0)
    parser.add_argument("--perm", help="compile a desired permutation")
    args = parser.parse_args()
    proc = PROCESSORS[args.processor]
    proc.verify()
    programs = proc.programs()
    print("permutations", len(programs), "maximum length", max(map(len, programs.values())))
    code = programs[args.perm] if args.perm else args.code
    print("program", code, "prefix", proc.compile(code))
    for tick,site,word,state in proc.replay(code, args.state):
        print(tick,site,word,state)
