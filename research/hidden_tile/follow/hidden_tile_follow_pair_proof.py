"""Generate two open-boundary passage tables for the disjoint probe.

Read the 197 possible input cylinders from the verified relay. Each
cylinder specifies n low bits with arbitrary continuation. First use a
dense forward projection to bound the reachable words at each step. Then
work backwards from the same 197 output cylinders. The Rule 30 preimages
of each cylinder are uniquely determined by its two eastern bits.
Keep the shortest sufficient prefixes covering the forward states.
Lean independently verifies all branches and the western clock.
"""

from functools import cache
import re

from research import REPO_ROOT
from research.hidden_tile.follow.hidden_tile_follow_pair import pattern
from research.hidden_tile.follow.hidden_tile_follow_return import merge, tick
from research.hidden_tile.overview.hidden_tile import _phase


@cache
def relay():
    text = (REPO_ROOT/"Rule30/HiddenTileRelayCheck.lean").read_text()
    tables = {}
    rx = (r"\| false, (\d+) => ⟨(\d+), (\d+), (0x[a-f0-9]+),\s*"
          r"(0x[a-f0-9]+),")
    for t, count, bits, low, data in re.findall(rx, text):
        d, b, v = int(data, 16), int(bits), int(low, 16)
        tables[int(t)] = [((d >> (40*i+9)) % 128, v+(((d >> (40*i+16)) % 2**24) << b))
                          for i in range(int(count))]
    return tables


def project(t):
    if t == 204:
        return max(n for n, _ in relay()[68])
    return max(n for n, _ in relay()[t % 68])+78*(2-t//68)


def forward(value):
    n = project(0)
    words = {((p+(i << k)) << 234) | value
             for k, p in relay()[68] for i in range(1 << (n-234-k))}
    result = [(n, words)]
    for t in range(1, 205):
        w = min(project(t)+1, n)
        mask = (1 << w)-1
        words = {tick(v | (i << n)) & mask
                 for i in range(1 << max(0, w+2-n)) for v in words}
        result.append((w, words))
        n = w
    return result


@cache
def inverse_byte(v, b):
    z = b << 8
    for i in reversed(range(8)):
        z |= (((v >> i) ^ ((z >> (i+1)) | (z >> (i+2)))) & 1) << i
    return z & 255


def preimage(k, v, b):
    z = b
    # The bottom chunk can be short. Left-align it, then drop the padding.
    for i in range(k-8, -8, -8):
        if i >= 0:
            z = (z << 8) | inverse_byte((v >> i) & 255, z & 3)
        else:
            z = (z << (8+i)) | (inverse_byte((v << -i) & 255, z & 3) >> -i)
    return k+2, z


def normalize(states):
    seen, out = {}, set()
    for k, p in sorted(states):
        if not any((p & mask) in group for mask, group in seen.items()):
            seen.setdefault((1 << k)-1, set()).add(p)
            out.add((k, p))
    return out


def shrink(goal, n, words, t, *, check=None):
    states = normalize({preimage(k, p, b) for k, p in goal for b in range(4)})
    groups = {}
    for k, p in normalize(merge(states)):
        groups.setdefault(k, set()).add(p)
    masks = [(k, (1 << k)-1, v) for k, v in sorted(groups.items())]
    new = set()
    for p in words:
        for k, mask, eligible in masks:
            if (p & mask) in eligible:
                if k > n:
                    raise ValueError("insufficient known width")
                new.add((k, p & mask))
                break
        else:
            raise ValueError(f"no cover at step {t}")
    if check is None:
        clock = _phase(0, t) % 4
        def check(p):
            return p % 4 == clock
    if not all(k >= 2 and check(p) for k, p in new):
        raise ValueError(f"early change at step {t}")
    return new


def trace(b):
    value = pattern(0, b)
    states = forward(value)
    goal = set(relay()[68])
    result = [relay()[68]]
    for t in reversed(range(1, 204)):
        goal = shrink(goal, *states[t], t)
        result.append(sorted(goal))
    result.append([(k+234, (v << 234) | value) for k, v in relay()[68]])
    return result[::-1]


def trees(rows, goal):
    loc = {v: i for i, v in enumerate(goal)}
    sizes = sorted({n for n, _ in goal})

    def path(k, p, depth=0):
        if depth >= 24:
            raise ValueError("deep tree")
        z = tick(p)
        for w in sizes:
            if w+2 > k:
                break
            i = loc.get((w, z % (1 << w)))
            if i is not None:
                return [i]
        if k > sizes[-1]+2:
            raise ValueError("uncovered leaf")
        left = path(k+1, p, depth+1)
        right = path(k+1, p | (1 << k), depth+1)
        return [201+len(left)]+left+right

    return [path(k, v) for k, v in rows]


def encode(rows, goal):
    lo, diff = rows[0][1], 0
    for k, v in rows:
        diff |= (lo ^ v) | (1 << k)
    n = (diff & -diff).bit_length()-1
    paths = trees(rows, goal) if goal else [[] for _ in rows]
    body = proof = pos = 0
    for i, ((k, v), path) in enumerate(zip(rows, paths)):
        if k-n >= 32 or v >> n >= 2**26 or pos >= 512 or len(rows) >= 200:
            raise ValueError("band overflow")
        body |= (pos | ((k-n) << 9) | ((v >> n) << 14)) << (40*i)
        for code in path:
            if code >= 256:
                raise ValueError("branch offset overflow")
            proof |= code << (8*pos)
            pos += 1
    return (f"⟨{len(rows)}, {n}, {hex(lo % (1 << n))},\n"
            f"      {hex(body)},\n      {hex(proof)}⟩")


def lean(b):
    label = "Query" if b else "Data"
    rows = [
        "import Rule30.HiddenFollowPair", "",
        "/- Generated by research/hidden_tile/follow/hidden_tile_follow_pair_proof.py. -/",
        "namespace Rule30.HiddenFollow.Pair."+label, "",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 80000000",
        "set_option Elab.async false", "",
    ]
    stages = trace(b)
    for i in range(12):
        rows.append(f"private def set{i} : Nat → Band")
        for t in range(17*i, 17*i+17+(i == 11)):
            goal = stages[t+1] if t < 204 else None
            rows.append(f"  | {t-17*i} => "+encode(stages[t], goal))
        rows.extend(["  | _ => ⟨0,0,0,0,0⟩", ""])
    rows.append("def table (t : Nat) : Band :=")
    for i in range(11):
        rows.append(f"  if t<{17*(i+1)} then set{i} (t-{17*i}) else")
    rows.extend(["  set11 (t-187)", "",
                 "private def ok (t : Nat) := (table t).check (table (t+1)) t", ""])
    for i in range(12):
        rows.append(f"private theorem part{i} : ∀ t : Fin 17,ok (t.val+{17*i})=true := by decide +kernel")
    rows.extend(["", f"theorem good : Good {str(bool(b)).lower()} table := by",
                 "  refine ⟨by decide +kernel,?_,by decide +kernel⟩",
                 "  intro t", "  change ok t.val=true"])
    for i in range(12):
        if i < 11:
            rows.append(f"  by_cases h{i} : t.val<{17*(i+1)}")
        prefix = "  · " if i < 11 else "  "
        if i > 0:
            rows.append(prefix+f"rw [show t.val=t.val-{i*17}+{i*17} by omega]")
            prefix = "    " if i < 11 else "  "
        rows.append(prefix+(f"exact part{i} ⟨_,by omega⟩" if i else "exact part0 ⟨t.val,h0⟩"))
    rows.extend(["", "end Rule30.HiddenFollow.Pair."+label, ""])
    return "\n".join(rows)


if __name__ == "__main__":
    for b, name in enumerate(("Data", "Query")):
        (REPO_ROOT/f"Rule30/HiddenFollowPair{name}.lean").write_text(lean(b))
