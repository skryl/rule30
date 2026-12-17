"""Replay the fixed-site NAND queue fixtures without using the synthesis algorithm."""
from research import REPO_ROOT
import argparse
from dataclasses import dataclass
import json
from pathlib import Path

from research.general.feedback.feedback import states, update
from research.general.rule30.rule30 import Row, binary

ROOT = REPO_ROOT


@dataclass(frozen=True)
class Template:
    n: int
    gap: int
    stride: int
    steps: int
    write_tests: int
    seed: int
    patch: str
    second: str = ""

    def __post_init__(self):
        if not 2 <= self.n <= 4 or self.gap < 2 or self.stride < self.gap*(self.n+1) or self.steps < self.n+1:
            raise ValueError("invalid geometry")
        if not 2 <= self.write_tests <= 2 << self.n:
            raise ValueError("invalid diagnostic set")
        for shift, strip in enumerate([self.patch]+([self.second] if self.second else [])):
            indices = [i-self.horizon for i, c in enumerate(strip) if c == 'x']
            if (set(strip)-set("01x") or indices != [i+shift for i in self.sites]
                    or len(strip) != self.horizon+self.n*self.gap+shift+1):
                raise ValueError("invalid data locations")

    @property
    def sites(self):
        return [j*self.gap for j in range(self.n+1)]

    @property
    def horizon(self):
        return self.stride*self.steps

    @property
    def separation(self):
        # Even the extra diagnostic step cannot mix the two strips.
        return 2*(self.horizon+self.stride)+self.n*self.gap+2

    def encode(self, word):
        if len(binary(word)) != self.n+1:
            raise ValueError("expected one register bit followed by the queue")
        def fill(strip):
            data = iter(word)
            return "".join(next(data) if c == "x" else c for c in strip)
        initial = fill(self.patch)
        if self.second:
            initial = initial.ljust(self.separation, "0")+fill(self.second)
        return Row(initial, -self.horizon)

    def change(self, flags, k):
        if k == 1 and flags & 1:
            return self.n
        if k == self.n and flags & 2:
            return 1
        return None

    def cases(self):
        for word in states(self.n):
            yield word, 0
            if int(word[::-1], 2) >= (2 << self.n)-self.write_tests:
                yield word, 1
            if word[1:] == "1"*self.n:
                yield word, 2
                yield word, 3

    def samples(self, word, flags=0, extra=0, scalar=False):
        """Yield the sites *before* any diagnostic flip at a checkpoint."""
        initial = self.encode(word)
        end = self.horizon+extra*self.stride
        locations = self.sites+([j+self.separation for j in self.sites] if self.second else [])
        if scalar:
            # A triangular cone computed at ordinary physical coordinates.
            # No values or side boundaries are replaced at later checkpoints.
            cells = [initial[j] for j in range(-end, locations[-1]+end+1)]
        else:
            # Packed version, with the low bit moving left one site per tick.
            x = int(initial.data[::-1], 2)
        for t in range(end+1):
            if t % self.stride == 0:
                k = t//self.stride
                if scalar:
                    raw = [cells[j+end-t] for j in locations]
                else:
                    raw = [(x >> (j+self.horizon+t)) & 1 for j in locations]
                if self.second:
                    raw = [a ^ b for a, b in zip(raw[:self.n+1], raw[self.n+1:], strict=True)]
                yield "".join(map(str,raw))
                slot = self.change(flags, k)
                if slot is not None:
                    if scalar:
                        cells[locations[slot]+end-t] ^= 1
                    else:
                        x ^= 1 << (locations[slot]+self.horizon+t)
            if scalar:
                cells = [a ^ (b | c) for a,b,c in zip(cells,cells[1:],cells[2:])]
            else:
                x = (x << 2) ^ ((x << 1) | x)

    def replay(self, word, flags=0, extra=0, scalar=False):
        expected = word
        for k, observed in enumerate(self.samples(word,flags,extra,scalar)):
            j = self.change(flags,k)
            yield dict(step=k, tick=k*self.stride, observed=observed,
                       expected=expected, flip_site=None if j is None else self.sites[j])
            if j is not None:
                expected = expected[:j]+str(1-int(expected[j]))+expected[j+1:]
            expected = update(expected)

    def validate(self, scalar=False):
        checks = failures = 0
        for word, flags in self.cases():
            for event in self.replay(word,flags,extra=1,scalar=scalar):
                if event["step"] <= self.steps:
                    if event["observed"] != event["expected"]:
                        raise AssertionError((word,flags,event))
                    checks += 1
                elif not flags and event["observed"] != event["expected"]:
                    failures += 1
        return dict(queue=self.n, samples=checks, inputs=2<<self.n, extra_step_failures=failures)


def fixtures():
    return [Template(**p) for p in json.loads((ROOT/"docs"/"queues.json").read_text())]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word",nargs="?",help="register followed by the queue, e.g. 111")
    parser.add_argument("--flags",type=int,choices=range(4),default=0,
                        help="diagnostic flips, 1 for the write, 2 for the head, 3 for both")
    parser.add_argument("--scalar",action="store_true",help="use the slow independent physical cone")
    args = parser.parse_args()
    if args.word is None:
        for p in fixtures():
            print(json.dumps(p.validate(args.scalar)),flush=True)
    else:
        p = next((p for p in fixtures() if p.n+1==len(args.word)),None)
        if p is None or (args.word,args.flags) not in p.cases():
            parser.error("unsupported input or diagnostic case")
        for event in p.replay(args.word,args.flags,extra=1,scalar=args.scalar):
            print(json.dumps(event))
