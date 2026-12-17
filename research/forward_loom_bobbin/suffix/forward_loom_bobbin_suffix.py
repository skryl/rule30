"""Append a finite suffix to any prefix to run an arbitrary Bobbin tape.

Builds the suffix using only the prefix and the desired initial FIFO.
No execution of the target program is needed. Explicit suffixes can be large.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, count, load, scan, send
from research.general.rule30.rule30 import binary


def budget(n):
    return n*(3*n+5)//2


def step(q, w):
    return send(0, tuple((q+r) % 5 for r in w)).ones


def shorten(w):
    """Find a word of at most 3n+1 rotations ending at a shorter offset list."""
    if not w:
        raise ValueError("nonempty offset list required")
    ps = []
    for _ in range(3*len(w)+1):
        candidates = [step(q, w) for q in range(5)]
        sizes = list(map(len, candidates))
        if sum(sizes) != 5*len(w):
            raise AssertionError("rotation average")
        if min(sizes) < len(w):
            p = sizes.index(min(sizes))
            return ps+[p], candidates[p]
        p = (4-w[0]) % 5 if not ps else 4
        w = candidates[p]
        ps.append(p)
    raise AssertionError("leading lineage")


def plan(w, q=None):
    """Each (q, w) controls one sweep. Ignore all target data at this stage."""
    stages = []
    if q is not None:
        stages.append((q, w))
        w = send(q, w).ones
    v = send(0, w).ones
    path = []
    while v:
        ps, v = shorten(v)
        path.extend(ps)
    for p in path+[0]:
        stages.append((p, w))
        w = send(p, w).ones
    if w:
        raise AssertionError("prefix residue")
    return stages


def steer(p, s):
    parts = []
    for r in s.ones:
        parts.append("0"*((r-1-p) % 5)+"1")
        p = (r-1) % 5
    return "".join(parts)+"0"*((s.write-p) % 5)


def pack(p, s):
    parts = []
    for r in s.ones:
        parts.append("0"*((r-p) % 5)+"1")
        p = (r+1) % 5
    return "".join(parts)+"0"*((s.write-p) % 5)


def recover(stages, target):
    for p, w in reversed(stages):
        b = steer(send(p, w).write, target)
        target = State(p, tuple(2 if ch == "1" else 3 for ch in b))
    return target


@dataclass(frozen=True)
class Extension:
    suffix: str
    tape: str
    sweeps: int


def compile_suffix(prefix, target, *, write=None):
    """For X/Y records use write=None. A raw prefix uses the selected final write."""
    prefix, target = binary(prefix), binary(target)
    if write is not None and write not in range(5):
        raise ValueError("write position outside 0..4")
    s = count(prefix) if write is None else scan(0, prefix)
    stages = plan(s.ones, write)
    r = recover(stages, scan(0, target))
    if write is None:
        suffix = steer(s.write, r)
        return Extension(suffix, load(prefix+suffix), len(stages)+2)
    suffix = pack(s.write, r)
    return Extension(suffix, prefix+suffix, len(stages))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("prefix", nargs="?", default="11")
    p.add_argument("target", nargs="?", default="001000")
    p.add_argument("--write", type=int, choices=range(5), help="raw prefix, final tape length modulo 5")
    args = p.parse_args()
    out = compile_suffix(args.prefix, args.target, write=args.write)
    s = scan(0, out.tape)
    for _ in range(out.sweeps):
        s = send(s.write, s.ones)
    if s != scan(0, args.target):
        raise AssertionError("FIFO mismatch")
    print("suffix", out.suffix)
    print("initial tape length", len(out.tape))
    print("sweeps", out.sweeps, "target FIFO", s)
