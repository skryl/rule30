"""Regenerate HiddenTileDrumRetreat.lean on stdout.

This search only proposes a certificate. The independent Lean checker
verifies both the forward alarm proofs and the phase inequalities.
"""
from functools import cache

from research.hidden_tile.drum_decision.drum_absorption import act, cold, pack, positive, slide, xdiff


def prove():
    """Collect positive witnesses for all three-bit initial prefixes."""
    solved = positive(12)
    entries = []

    def add(p, n, z, name, *args):
        entries.append((p, n, z, 0, 0, name, *args))
        return len(entries) - 1

    @cache
    def emit(p, n, z):
        if p in (0, 87) or (p == 63 and n >= 5 and z % 32 == 6):
            return add(p, n, z, "end")
        cost = solved[p, xdiff(p, n, z), n]
        target = slide(p, n, z)
        if target:
            m, q, h, y = target
            for k in range(1, h + 1):
                u = y % (1 << k)
                if solved.get((q, xdiff(q, k, u), k), cost) < cost:
                    return add(p, n, z, "step", m, emit(q, k, u))
        return add(p, n, z, "split", emit(p, n + 1, z), emit(p, n + 1, z + (1 << n)))

    roots, open_cases = {}, []
    for p in range(91):
        for z in range(8):
            if z % 2 == cold(p, 0, 1):
                continue
            n = act(solved, p, 3, z)
            if n:
                roots[p, z] = emit(p, n, z % (1 << n))
            else:
                open_cases.append((p, z))
    return entries, roots, open_cases


def costs(open_cases):
    """Find a phase potential by relaxing all admissible one-step edges."""
    possible = {p for p, z in open_cases}
    credit = [0 if p in possible else 255 for p in range(91)]
    edges = []
    for p, z in open_cases:
        target = slide(p, 3, z)
        for m in ([target[0]] if target else range(3, 23)):
            q = (p + 85 + 7 * m) % 91
            edges.append((p, q, m))
    for _ in range(91):
        before = credit[:]
        for p, q, m in edges:
            credit[q] = max(credit[q], credit[p] + 19 - 7 * m)
        if credit == before:
            assert max(credit[p] for p in possible) <= 136
            return credit
    raise ValueError("no bounded assignment")


def code():
    entries, roots, pending = prove()
    bounds = []
    table = sum(pack(row, bounds) << (96 * k) for k, row in enumerate(entries))
    links = sum(roots.get((p, z), 1023) << (10 * (8 * p + z))
                for p in range(91) for z in range(8))
    cost = sum(v << (8 * p) for p, v in enumerate(costs(pending)))
    return f'''import Rule30.HiddenTileDrumFull

/-! The first three bits of an unexpected prefix either launch
an alarm or satisfy a strict inequality between finite phase costs. -/
namespace Rule30.HiddenTile.Drum.Retreat
open Absorb (read next verified)

def table : Nat := {table:#x}
def links : Nat := {links:#x}
def cost (p : Nat) := ({cost:#x}>>>(8*p))%256

def root (p z : Nat) := (links>>>(10*(8*p+z)))%1024

def Moves (p z : Nat) := cost p≤136 ∧ ∀ m : Fin 23,
    (∀ i : Fin 3, i.val≤m.val →
      ((next p 3 z).testBit i.val=field (p+1) (↑i.val-1) ↔ i.val<m.val)) →
    cost p+19≤7*m.val+cost ((p+85+7*m.val)%91)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 5000 in
theorem certificate : verified table {len(entries)}=true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem cover : ∀ p : Fin 91, ∀ z : Fin 8, z.val.testBit 0≠field p.val 0 →
    let k := root p.val z.val
    if k<{len(entries)} then (read table k).covers p.val 3 16 0 z.val 0 127=true
    else Moves p.val z.val := by
  unfold Moves
  decide +kernel

end Rule30.HiddenTile.Drum.Retreat
'''


if __name__ == "__main__":
    print(code(), end="")
