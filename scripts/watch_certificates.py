"""Render Lean source for the two trees produced by watch_ranks.cpp.

The estimated work determines only the division into lemmas. Each lemma
contains its own calculation, checked by the Lean kernel.
"""

import argparse
from pathlib import Path


class Tree:
    __slots__ = ("rank", "children", "leaves", "packed")

    def __init__(self, rank, children=()):
        self.rank = rank
        self.children = children
        if not children:
            self.leaves = 1
            self.packed = bytes([rank])
            return
        left, right = children
        self.leaves = left.leaves + right.leaves
        self.packed = None
        if left.packed and right.packed and len(left.packed) <= 255:
            header = bytes([128 + rank, len(left.packed)])
            self.packed = header + left.packed + right.packed

    def child(self, bit):
        return self.children[bit] if self.children else self

    def seek(self, depth, bits):
        tree = self
        for _ in range(depth):
            tree = tree.child(bits & 1)
            bits >>= 1
        return tree

    def expr(self, depth):
        if not self.children:
            return f"(.leaf {self.rank})"
        if self.packed:
            return f"(read {depth} 0x{self.packed[::-1].hex()})"
        left, right = self.children
        return f"(.fork {self.rank} {left.expr(depth)}\n    {right.expr(depth)})"


def read_tree(path, depth):
    data = iter(path.read_bytes())

    def read(level):
        tag = next(data, None)
        if tag is None or level > depth:
            raise ValueError(f"short or too deep tree in {path}")
        if tag < 128:
            return Tree(tag)
        return Tree(tag - 128, (read(level + 1), read(level + 1)))

    def join(trees):
        if len(trees) == 1:
            return trees[0]
        a, b = join(trees[::2]), join(trees[1::2])
        return Tree(max(a.rank, b.rank), (a, b))

    # The first byte of the input word indexes 256 independent subtrees.
    roots = [read(8) for _ in range(256)]
    if next(data, None) is not None:
        raise ValueError(f"extra data in {path}")
    return join(roots)


def advance(x):
    for bit in (0, 1, 1, 1):
        x = (2*x + bit) ^ (x | (x >> 1))
    return x


STENCIL = [(advance(v) >> 4) & 1 for v in range(512)]


class Proof:
    def __init__(self, tree, pace):
        self.pace = pace
        self.limit = 7000 if pace else 4500
        self.subject = "true tempo" if pace else "false candidate"
        self.work = {}

        def count(source, target, fee, window, d, x):
            if not source.children:
                if (pace and not target.rank) or source.rank >= target.rank + fee:
                    return 1
                if not target.children:
                    raise ValueError(f"incorrect rank at {d} bits of {x}")
            cost = 1
            for bit in range(2):
                word = window + 256*bit
                cost += count(source.child(bit), target.child(STENCIL[word]), fee,
                              word >> 1, d + 1, x + (bit << d))
            if cost > self.limit:
                self.work[d, x] = cost
            return cost

        def estimate(d, x):
            if d < 8:
                cost = estimate(d + 1, x) + estimate(d + 1, x + (1 << d))
            elif pace and x & 1:
                cost = 1
            else:
                fee = int(x % 128 != 50) if pace else x & 1
                dest = (tree.seek(11, advance(50 + 128*x)) if x & 1
                        else tree.seek(4, advance(x)))
                cost = count(tree.seek(8, x), dest, fee, x, d, x)
            self.work[d, x] = cost
            return cost

        estimate(0, 0)

    def split(self, d, x, limit, leaf):
        """Generate a proof by joining disjoint zero and one subcases."""
        if self.work.get((d, x), self.limit) <= limit:
            return leaf(d, x)
        left = self.split(d + 1, x, limit, leaf)
        right = self.split(d + 1, x + (1 << d), limit, leaf)
        return f"(combine (d:={d}) (i:={x}) {left} {right})"

    def certify(self, d, x, output):
        def leaf(k, i):
            name = f"slice{k}x{i}"
            output.append(f"private theorem {name} : Prefix {self.subject} {k} {i} :=\n"
                          f"  certify (h:={max(0, 8-k)}) covers (by decide) (by decide +kernel)\n")
            return name

        return display(self.split(d, x, self.limit, leaf))


def display(expr):
    return expr.replace(" (combine", "\n  (combine")


NAMESPACE = "Rule30.Watched.Control.Edge.Descent.Tree"
PREFIX = "Rule30.WatchCertificate."
OPTIONS = """set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false
"""


def pace_file(tree, directory):
    proof = Proof(tree, True)
    slices = []
    result = proof.certify(0, 0, slices)
    text = f"""import Rule30.WatchTreePortion
{OPTIONS}namespace {NAMESPACE}

noncomputable def tempo : Tree :=
  {tree.expr(44)}

private theorem covers : tempo.bounded 122 = true := by decide +kernel
{''.join(slices)}
theorem certified : Prefix true tempo 0 0 :=
  {result}

noncomputable def clockPace : Pace 122 := makePace covers certified

end {NAMESPACE}
"""
    (directory / "WatchTreePace.lean").write_text(text)


def budget_data(tree):
    definitions = ["""private theorem sealFork {n r : Nat} {a b : Tree} (h : r ≤ n)
    (l : a.bounded r=true) (s : b.bounded r=true) :
    (fork r a b).bounded n=true := by simp [bounded,h,l,s]

"""]

    def emit(node, bound, root=False):
        if node.leaves <= 3000:
            expr = node.expr(72)
            reason = "by decide +kernel"
        else:
            a, h = emit(node.children[0], node.rank)
            b, k = emit(node.children[1], node.rank)
            expr = f"(.fork {node.rank} {a} {b})"
            reason = f"sealFork (by decide) {h} {k}"
        index = len(definitions)
        name = "candidate" if root else f"t{index}"
        lemma = "covers" if root else f"bound{index}"
        access = "" if root else "private "
        definitions.append(f"{access}noncomputable def {name} : Tree :=\n  {expr}\n"
                           f"{access}theorem {lemma} : {name}.bounded {bound} = true := {reason}\n\n")
        return name, lemma

    emit(tree, 87, True)
    return "".join(definitions)


def budget_files(tree, directory):
    directory.mkdir(exist_ok=True)
    namespace = NAMESPACE + ".Count"

    def save(name, imports, body):
        text = "".join(f"import {module}\n" for module in imports)
        text += f"""
/-! Generated finite certificate, checked independently by the kernel.
See WATCH_DEADLINE.md for the argument and replay instructions. -/
{OPTIONS}
namespace {namespace}

{body}
end {namespace}
"""
        (directory / (name + ".lean")).write_text(text)

    save("Data", ["Rule30.WatchTreePortion"], budget_data(tree))
    proof = Proof(tree, False)
    regions = []

    def region(d, x):
        name = f"region{d}x{x}"
        regions.append((d, x, name))
        return name

    # Limit memory by building two chains of modules with similar workloads.
    target = 80000
    root = display(proof.split(0, 0, target, region))
    chains = [PREFIX + "Data", PREFIX + "Data"]
    work = [0, 0]
    pieces = []
    cost = index = 0
    for d, x, name in regions:
        result = proof.certify(d, x, pieces)
        pieces.append(f"theorem {name} : Prefix false candidate {d} {x} :=\n  {result}\n")
        cost += proof.work.get((d, x), proof.limit)
        if cost >= target or name == regions[-1][2]:
            lane = work.index(min(work))
            module = f"Part{index:02}"
            save(module, [chains[lane]], "\n".join(pieces))
            chains[lane] = PREFIX + module
            work[lane] += cost
            cost = 0
            pieces.clear()
            index += 1
    save("Root", chains, f"theorem all : Prefix false candidate 0 0 :=\n  {root}\n\n"
         "noncomputable def allowance : Budget 87 := makeBudget covers all\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pace", type=Path)
    parser.add_argument("budget", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    pace_file(read_tree(args.pace, 43), args.output)
    budget_files(read_tree(args.budget, 71), args.output / "WatchCertificate")


if __name__ == "__main__":
    main()
