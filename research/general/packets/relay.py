"""Exact simulation and independent certificates for a programmable wire reader."""
from research import REPO_ROOT
import argparse
from collections import deque
from dataclasses import dataclass
from functools import cache
from itertools import product
import json
from pathlib import Path

from research.general.counted.wire import A, B
from research.general.rule30.rule30 import Row

ROOT = REPO_ROOT


def expand(word):
    return "".join({"A": A, "B": B}[tile] for tile in word)


def packed(word):
    return int(word[::-1], 2)


def evolve(x, ticks):
    # Site i at tick t in this frame reads physical site i+t.
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


@cache
def loss(last):
    """How much of a known prefix can its right exterior affect in three ticks?"""
    changed = 0
    baseline = evolve(last, 3)
    for suffix in range(64):
        changed |= (evolve(last | suffix << 6, 3) ^ baseline) & 63
    return 0 if not changed else 7-(changed & -changed).bit_length()


@dataclass(frozen=True)
class Machine:
    width: int
    ticks: int
    states: list
    commands: dict

    def __post_init__(self):
        assert 0 < self.ticks <= self.width and self.ticks % 3 == 0
        assert len(set(map(len, self.states))) == 1
        assert len(set(self.states)) == len(self.states)
        for name, (word, transition) in self.commands.items():
            assert len(expand(word)) == self.width, name
            assert len(transition) == len(self.states)
            assert all(0 <= s < len(self.states) for s in transition)

    @property
    def shift(self):
        return self.ticks-self.width

    def packet(self, name):
        return expand(self.commands[name][0])

    def act(self, name, state):
        return self.commands[name][1][state]

    def programs(self):
        """Breadth-first representatives of all transformations on register states."""
        initial = tuple(range(len(self.states)))
        todo = deque([initial])
        words = {initial: ()}
        while todo:
            previous = todo.popleft()
            for c in self.commands:
                new = tuple(self.act(c, x) for x in previous)
                if new not in words:
                    words[new] = words[previous]+(c,)
                    todo.append(new)
        return words

    def seed(self, state, program, right="0"):
        if not 0 <= state < len(self.states):
            raise ValueError("unknown initial state")
        instructions = "".join(self.packet(c) for c in reversed(program))
        left = self.packet(next(iter(self.commands)))[::-1]
        return Row(instructions+self.states[state], -len(instructions), left, right)

    def replay(self, state, program, right="0", extra=0):
        """Physical cell samples. Command semantics never update this orbit."""
        initial = self.seed(state, program, right)
        size = len(self.states[0])
        end = (len(program)+extra)*self.ticks
        left = initial.start-extra*self.width
        x = sum(initial[i] << (i-left) for i in range(left, size+end))
        for k in range(len(program)+extra+1):
            j = k*self.shift
            raw = format(x >> (j-k*self.ticks-left) & ((1 << size)-1), f"0{size}b")[::-1]
            yield dict(tick=k*self.ticks, site=j, state=self.states.index(raw), raw=raw)
            x = evolve(x, self.ticks)

    def lengths(self, name, state):
        """Bound on the guaranteed prefix including the preceding packet."""
        word = self.packet(name)+self.states[state]
        n, x = len(word), packed(word)
        lengths = []
        for _ in range(self.ticks//3):
            assert n >= 6
            n -= loss(x >> (n-6) & 63)
            x = evolve(x, 3)
            lengths.append(n+self.width)
        return lengths

    def verify(self):
        """Verify the incoming stream, processing step and all arbitrary right seams."""
        for a, b, c in product(self.commands, repeat=3):
            line = self.packet(a)+self.packet(b)+self.packet(c)
            assert evolve(packed(line), self.ticks) & ((1 << self.width)-1) == packed(self.packet(a))
        for a, b, state in product(self.commands, self.commands, range(len(self.states))):
            word = self.packet(a)+self.packet(b)+self.states[state]
            n, x = len(word), packed(word)
            for size in self.lengths(b, state):
                assert 0 <= size <= n
                out = evolve(x, 3)
                for u in range(64):
                    z = (x & ((1 << n)-1)) | (u << n)
                    assert (evolve(z, 3) ^ out) & ((1 << size)-1) == 0
                n, x = size, out
            goal = self.packet(a)+self.states[self.act(b, state)]
            assert len(goal) <= n and x & ((1 << len(goal))-1) == packed(goal)


def machines():
    return {name: Machine(**p) for name, p in json.loads((ROOT/"docs/packets.json").read_text()).items()}


if __name__ == "__main__":
    models = machines()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("machine", choices=models, nargs="?")
    parser.add_argument("commands", nargs="*")
    parser.add_argument("--initial", type=int, default=0)
    parser.add_argument("--extra", type=int, default=0)
    args = parser.parse_args()
    if not args.machine:
        for name, model in models.items():
            model.verify()
            programs = model.programs()
            print(name, "verified", len(programs), "transformations, maximum program length",
                  max(map(len, programs.values())))
    else:
        model = models[args.machine]
        if not 0 <= args.initial < len(model.states) or args.extra < 0:
            parser.error("invalid initial state or count")
        if any(c not in model.commands for c in args.commands):
            parser.error("available commands are "+", ".join(model.commands))
        for event in model.replay(args.initial, args.commands, extra=args.extra):
            print(json.dumps(event))
