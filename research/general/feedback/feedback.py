"""Search and replay NAND feedback using physical sites in a single Rule 30 orbit."""
from research import REPO_ROOT
import argparse
from dataclasses import asdict, dataclass
from itertools import product
import json
from pathlib import Path
import subprocess

from research.general.carrier.carrier import BACKGROUND
from research.general.rule30.rule30 import Row, binary
from research.general.counted.wire import CODE

ROOT = REPO_ROOT


def phases(period):
    """Blank and each rotation, in the outward indexing convention of Row."""
    return ["0"] + [period[i:]+period[:i] for i in range(len(period))]


LEFT, RIGHT = phases(BACKGROUND[::-1]), phases(CODE["_"])


def states(n):
    for bits in product("01", repeat=n+1):
        yield "".join(bits)


def update(word):
    """Keep the old head as the new register and append NAND(r, head)."""
    return word[1:] + str(int(word[:2] != "11"))


@dataclass(frozen=True)
class Layout:
    zero: str
    one: str
    left: str
    right: str
    reverse: bool
    probe: int
    stride: int

    def __post_init__(self):
        if (not binary(self.zero) or len(binary(self.one)) != len(self.zero)
                or not binary(self.left) or not binary(self.right)
                or not 0 <= self.probe < len(self.zero)
                or self.one[self.probe] == self.zero[self.probe] or self.stride < 1):
            raise ValueError("invalid code, periods, probe or clock")

    def encode(self, word):
        word = binary(word)
        data = "".join(self.one if c == "1" else self.zero for c in (word[::-1] if self.reverse else word))
        return Row(data, 0, self.left, self.right)

    def decode(self, cells):
        bits = cells[self.probe::len(self.zero)]
        word = "".join(str(int(c)^int(self.zero[self.probe])) for c in bits)
        return word[::-1] if self.reverse else word

    def replay(self, initial, steps):
        row = self.encode(initial)
        expected = initial
        for t, cells in enumerate(row.cone(0, len(row.data)-1, self.stride*steps)):
            if t % self.stride:
                continue
            yield dict(tick=t, expected=expected, observed=self.decode(cells),
                       exact="".join(map(str, cells)) == self.encode(expected).data)
            expected = update(expected)


def check(layout, n, steps):
    """Require all initial inputs and all earlier checkpoints to pass."""
    exact = True
    failures = []
    for initial in states(n):
        for index, obs in enumerate(layout.replay(initial, steps)):
            if index == 1:
                exact &= obs["exact"]
            if obs["observed"] != obs["expected"]:
                failures.append(dict(initial=initial, **obs))
                break
    failed = min(failures, key=lambda f: (f["tick"], f["initial"]), default=None)
    return exact, failed


def sieve(n, width, lo, hi, left=LEFT, right=RIGHT, backend="auto", threads=1):
    args = [str(ROOT/"feedback_fast"), "--width", str(width), "--queue", str(n),
            "--lo", str(lo), "--hi", str(hi), "--backend", backend, "--threads", str(threads)]
    for flag, tails in (("--left", left), ("--right", right)):
        for tail in tails:
            args.extend([flag, tail])
    result = json.loads(subprocess.check_output(args, text=True))
    candidates = []
    for t, l, r, reverse, probe, packed, exact in result["hits"]:
        data = format(packed, f"0{2*width}b")[::-1]
        layout = Layout(data[:width], data[width:], left[l], right[r], bool(reverse), probe, t)
        candidates.append((layout, bool(exact)))
    return result["backend"], candidates


def search(n, width, rotations=3, backend="auto", threads=1):
    if rotations < 1:
        raise ValueError("positive number of rotations required")
    lo = (n+1)*width
    hi = lo+width
    actual, layouts = sieve(n, width, lo, hi, backend=backend, threads=threads)
    steps = n*rotations
    hits = []
    for layout, exact in layouts:
        replay_exact, failure = check(layout, n, steps)
        if replay_exact != exact or (failure and failure["tick"] == layout.stride):
            raise AssertionError(f"scalar and native disagree on {layout}")
        hits.append(dict(layout=asdict(layout), exact_first=exact, first_failure=failure))
    # For each probe, the bit in the one-word is forced to be the complement
    # of that in the zero-word. A layout may admit more than one probe.
    families = 2*len(LEFT)*len(RIGHT)*(hi-lo+1)
    return dict(queue=n, width=width, clocks=[lo, hi], steps=steps, backend=actual,
                layouts=families*(1<<width)*((1<<width)-1),
                probes=families*width*(1<<(2*width-1)), hits=hits,
                passed=sum(h["first_failure"] is None for h in hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--queue", type=int, default=2)
    parser.add_argument("--width", type=int, default=6)
    parser.add_argument("--rotations", type=int, default=3)
    parser.add_argument("--backend", choices=["auto","scalar","avx2","avx512"], default="auto")
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--sweep", action="store_true", help="run all 12 baseline searches")
    args = parser.parse_args()
    jobs = product(range(2,5),range(3,7)) if args.sweep else [(args.queue,args.width)]
    for n, b in jobs:
        result = search(n,b,args.rotations,args.backend,args.threads)
        print(json.dumps(result,separators=(",",":")),flush=True)
