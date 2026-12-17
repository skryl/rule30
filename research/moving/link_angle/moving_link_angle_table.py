"""Rebuild the compact Lean proof tables for the 41/53 discrepancy test.

Only the resulting exclusion claims are used by Lean. Each child's
physical interpretation and every preimage are checked in the kernel.
The search below chooses a short proof among many valid ones.
"""
from argparse import ArgumentParser
from array import array
from functools import cache
from heapq import heappop, heappush
from pathlib import Path

from research.moving.link_angle import moving_link_angle as angle


def prefixes(phase):
    """Create the trie of candidates from successive elimination rounds."""
    rows = [angle.row(phase, t) for t in range(53)]
    live = [{0, 1} for _ in rows]
    frontier = [[(0, 2*t), (1, 2*t+1)] for t in range(53)]
    child = array('i', [-1])*106
    index = {128+64*z+t: 2*t+z for t in range(53) for z in range(2)}
    names = array('Q', (128+64*z+t for t in range(53) for z in range(2)))
    for w in range(1, 55):
        change = True
        while change:
            change = False
            for dt, times, edge in ((1, range(52, -1, -1), angle.successors),
                                    (-1, range(53), angle.predecessors)):
                for t in times:
                    other = live[(t+dt) % 53]
                    wall = rows[t if dt == 1 else t-1]
                    erase = [z for z in live[t] if other.isdisjoint(edge(wall, w, z))]
                    if erase:
                        change = True
                        live[t].difference_update(erase)
        if all(z & 1 == angle.bit(phase+1) for z in live[0]):
            return child, index, names
        for t, old in enumerate(frontier):
            new = []
            for z, key in old:
                if z not in live[t]:
                    continue
                child[key] = len(child)
                for value in (z, z | 1 << w):
                    tag = ((2 << w) | value)*64+t
                    index[tag] = len(child)
                    names.append(tag)
                    new.append((value, len(child)))
                    child.append(-1)
            frontier[t] = new
            live[t] = {z for z, _ in new}
    raise ValueError(f"phase {phase} unresolved")


def targets(rows, t, w, z, rule):
    """All four choices, keeping every known output or preimage cell."""
    if rule == 1:
        delta, left, _, right = rows[t]
        for b in range(4):
            old = left | z << 2 | b << (w+2)
            y = old ^ ((old >> 1) | (old >> 2))
            if y % (2 << delta) == right:
                yield b, (t+1) % 53, w+1-delta, y >> (1+delta)
    else:
        delta, left, _, right = rows[t-1]
        for b in range(4):
            old = angle.back(right | z << (1+delta), w+1+delta, b)
            if old % 4 == left:
                yield b, (t-1) % 53, w+1+delta, old >> 2


def search(phase):
    """Each word has up to three ways to prove it forbidden.

    Reaching a word allows its use at every extension. Once all children
    of one rule are reached, queue it with a cost greater than theirs.
    Thus every selected derivation is acyclic. The cost penalizes both
    depth and breadth, without assuming optimality.
    """
    child, index, names = prefixes(phase)
    rows = [angle.row(phase, t) for t in range(53)]
    n = len(child)
    # Store four references for each rule, and an inverse linked list
    # for each child. Flat arrays bound the peak memory on phase 376.
    refs = array('i', [-1])*(12*n)
    prev = array('i', [-1])*(12*n)
    head = array('i', [-1])*n
    left = bytearray(3*n)
    pending = []

    def subscribe(node, rule, b, target):
        key = 3*node+rule
        pos = 4*key+b
        refs[pos] = target
        prev[pos] = head[target]
        head[target] = pos
        left[key] += 1

    for node, tag in enumerate(names):
        y, t = divmod(tag, 64)
        w = y.bit_length()-1
        z = y - (1 << w)
        if child[node] >= 0:
            for b in (0, 1):
                subscribe(node, 0, b, child[node]+b)
        for rule in (1, 2):
            for b, at, width, value in targets(rows, t, w, z, rule):
                # Longest matching trie prefix, including the case where
                # only an ancestor was reached by the search.
                mask = 1 << width
                while (j := index.get((mask | value % mask)*64+at)) is None:
                    mask >>= 1
                subscribe(node, rule, b, j)
            if not left[3*node+rule]:
                heappush(pending, (1., node, rule))

    del index
    root = 1-angle.bit(phase+1)
    owner = array('i', [-1])*n
    chosen = bytearray(n)
    cost = array('d', [0])*n

    def claim(node, base):
        if owner[node] >= 0:
            return
        owner[node] = base
        pos = head[node]
        while pos >= 0:
            key = pos//4
            left[key] -= 1
            i, k = divmod(key, 3)
            if not left[key] and owner[i] < 0:
                costs = {}
                for j in refs[4*key:4*key+4]:
                    if j >= 0:
                        costs[owner[j]] = cost[owner[j]]
                high = max(costs.values())
                total = 0.
                for q in costs.values():
                    total += q
                heappush(pending, (1+high+0.75*(total-high), i, k))
            pos = prev[pos]
        if child[node] >= 0:
            claim(child[node], base)
            claim(child[node]+1, base)

    while owner[root] < 0:
        weight, node, rule = heappop(pending)
        if owner[node] < 0:
            chosen[node] = rule
            cost[node] = weight
            claim(node, node)

    output = []

    @cache
    def visit(node):
        y, t = divmod(names[node], 64)
        w = y.bit_length()-1
        z = y-(1 << w)
        rule = chosen[node]
        dt = (0, 1, -1)[rule]
        pos = 12*node+4*rule
        links = [visit(owner[j]) if j >= 0 else -1 for j in refs[pos:pos+4]]
        lo, hi = int(dt == -1), int(dt == 1)
        for j in links:
            if j >= 0:
                lo = max(lo, output[j][4]-dt)
                hi = max(hi, output[j][5]+dt)
        output.append((t, w, z, rule, lo, hi, *links))
        return len(output)-1

    visit(root)
    visit.cache_clear()
    return output

def page(phase, items, size):
    """152 bits per entry, followed by the witnesses for retreats."""
    main = old = number = 0
    for r, (t, w, z, k, u, v, *refs) in enumerate(items):
        a = t | w << 6 | u << 12 | v << 21 | z << 29 | k << 83
        for j, ref in enumerate(refs):
            a |= max(0, ref) << (85+15*j)
        if k == 2:
            a |= number << 145
            d, _, _, right = angle.row(phase, t-1)
            for j in range(4):
                x = angle.back(right | z << (1+d), w+1+d, j)
                old |= x << (232*number+58*j)
            number += 1
        if a >> 152:
            raise ValueError("entry too large")
        main |= a << (152*r)
    return main | old << (152*size)


def choose(names):
    def loop(a, b):
        if b-a == 1:
            return names[a]
        c = (a+b)//2
        return f"(bif i.ble {c-1} then {loop(a,c)} else {loop(c,b)})"

    return loop(0, len(names))


HEADER = """import Rule30.MovingLinkSieve

/-! Finite exclusions, each checked by kernel reduction. -/
namespace Rule30.MovingLink.Angle

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000"""
FOOTER = "\nend Rule30.MovingLink.Angle\n"
DEEP = 376
LARGE = (94, 115, 176, 231, 291)

def block(p, items, size, visibility):
    names = []
    for j in range(0, len(items), size):
        data = page(p, items[j:j+size], size)
        names.append(f"page{len(names)}")
        yield f"private def {names[-1]} : Nat := {hex(data)}"
    yield f"\nprivate def block (i : Nat) : Nat := {choose(names)}"
    yield f"{visibility}def bank (j : Nat) := (block (j/{size}) >>> (152*(j%{size})))%2^152"
    yield f"{visibility}def back (j : Nat) := block (j/{size}) >>> ({152*size}+232*(bank j >>> 145))\n"


def table(p, items, size=96, start=0, end=None):
    yield f"\nnamespace Phase{p}\n"
    stop = min(end or len(items), len(items))
    if not start:
        yield from block(p, items, size, "private " if not end else "")
        yield f"private theorem start : Good {p} bank 0 := empty {p} bank"
        last = "start"
    else:
        last = f"upto{start}"
    for j in range(start, stop, size):
        length = min(size, stop-j)
        visibility = "" if j+length == stop < len(items) else "private "
        yield f"{visibility}theorem upto{j+length} : Good {p} bank {j+length} :="
        yield f"  Good.extend (back:=back) (n:={length}) {last} (by decide +kernel)"
        last = f"upto{j+length}"
    if stop == len(items):
        yield f"\ntheorem ruled : Rated {p} :="
        yield f"  Good.rated (n:={len(items)-1}) {last} (by decide +kernel)"
    yield f"\nend Phase{p}"


def small(books):
    pages = {0: 0}
    keys = 0
    for p in range(533):
        if p not in books:
            continue
        data = books[p]
        n = len(data)
        if n >= 128:
            raise ValueError(f"unexpected size at {p}")
        a = n | page(p, data, n) << 7
        keys |= pages.setdefault(a, len(pages)) << (8*p)
    if len(pages) > 256:
        raise ValueError("index overflow")
    names = []
    for value, index in pages.items():
        names.append(f"code{index}")
        yield f"private def {names[-1]} : Nat := {hex(value)}"
    yield f"private def listing (i : Nat) := {choose(names)}"
    yield f"private def packet (p : Nat) := listing (({hex(keys)} >>> (8*p))%256)"
    yield CHECK


CHECK = """
private def count (p : Nat) := packet p%128
private def bank (p k : Nat) := (packet p >>> (7+152*k))%2^152
private def back (p k : Nat) := packet p >>> (7+152*count p+232*(bank p k >>> 145))

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal (bit)

private def passes (p : Nat) :=
  count p==0 ||
    (verified p (bank p) (back p) 0 (count p) &&
     (unpack (bank p (count p-1))).fits 0 1 (past p) (future p) (!bit (↑p+1)).toNat)

private theorem each : ∀ p : Fin 533, passes p.val=true := by decide +kernel

private theorem other : ∀ p : Fin 533, count p.val=0 →
    p.val=94 ∨ p.val=115 ∨ p.val=176 ∨ p.val=231 ∨ p.val=291 ∨ p.val=376 :=
  by decide +kernel

theorem remainder (p : Fin 533) (e : p.val≠376) : Rated p.val := by
  by_cases z : count p.val=0
  · rcases other p z with h|h|h|h|h|h
    · rw [h];exact Phase94.ruled
    · rw [h];exact Phase115.ruled
    · rw [h];exact Phase176.ruled
    · rw [h];exact Phase231.ruled
    · rw [h];exact Phase291.ruled
    exact False.elim (e h)
  have h := each p
  rw [passes,Bool.or_eq_true,beq_iff_eq] at h
  have t := h.resolve_left z
  rw [Bool.and_eq_true] at t
  have a := (empty p.val (bank p.val)).extend t.1
  rw [show 0+count p.val=count p.val-1+1 by omega] at a
  exact a.rated t.2
"""

def margins(books):
    data = 0
    for p, items in books.items():
        _, _, _, _, a, b, *_ = items[-1]
        data |= (a+512*b) << (17*p)
    yield HEADER
    yield f"\nprivate def margins : Nat := {hex(data)}"
    yield """
def past (p : Nat) := (margins >>> (17*p))%512
def future (p : Nat) := (margins >>> (17*p+9))%256

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal (bit)

def Rated (p : Nat) := Bad p 0 1 (past p) (future p) (!bit (↑p+1)).toNat

theorem Good.rated {p n : Nat} {bank : Nat → Nat} (g : Good p bank (n+1))
    (h : (unpack (bank n)).fits 0 1 (past p) (future p) (!bit (↑p+1)).toNat=true) :
    Rated p := Entry.apply (g n (by omega)) h

theorem marginsBound : ∀ p : Fin 533, past p.val≤263 ∧ future p.val≤128 :=
  by decide +kernel

theorem Rated.excludes {p : Nat} (h : Rated p) (l : p<533) : Excluded p := by
  intro x d S A B t e a b g
  have q := marginsBound ⟨p,l⟩
  change past p≤263 ∧ future p≤128 at q
  exact h x d S A B t e (by omega) (by omega) g
"""
    yield FOOTER


def deep(items):
    # Keep the kernel's peak memory bounded. Imports make each batch
    # depend on the preceding one, including in a parallel Lake build.
    section = 96*48
    previous = "MovingLinkSieve"
    for a in range(0, len(items), section):
        name = "MovingLinkDeep" + (str(a//section+1) if a+section < len(items) else "")
        header = HEADER.replace("MovingLinkSieve", previous) + "\nset_option Elab.async false"
        if name == "MovingLinkDeep":
            header = "import Rule30.MovingLinkMargins\n" + header
        source = (header, *table(DEEP, items, start=a, end=a+section), FOOTER)
        yield name, "\n".join(source)
        previous = name


def rest(books):
    yield HEADER.replace("MovingLinkSieve", "MovingLinkMargins") + "\nset_option Elab.async false"
    for p in LARGE:
        yield from table(p, books[p])
    yield ""
    yield from small({p: books[p] for p in range(533) if p != DEEP and p not in LARGE})
    yield FOOTER


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="output directory for the Lean modules")
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    books = {p: search(p) for p in range(533)}
    output = args.directory / "MovingLinkMargins.lean"
    output.write_text("\n".join(margins(books)))
    print(output, flush=True)
    output = args.directory / "MovingLinkRest.lean"
    output.write_text("\n".join(rest(books)))
    print(output, flush=True)
    for name, source in deep(books[DEEP]):
        output = args.directory / f"{name}.lean"
        output.write_text(source)
        print(output, flush=True)


if __name__ == "__main__":
    main()
