"""Build a finite certificate for all exterior returns before tick 64.

At fixed time t the state (t,a,b) records the t low bits a of the
evolving exterior and the t OR bits b of its two low cells. Start with
the blank exterior. Prepending a cell preserves a return precisely when
b has even parity. Each accepting edge records a possible child index.
Lean verifies that the table includes every root and is closed under
both choices of the prepended cell, for arbitrary exterior length.
"""

from __future__ import annotations

from research import REPO_ROOT
import argparse
from pathlib import Path

from research.transit.study_return.transit_return import Trace

CATALOG = REPO_ROOT / "Rule30" / "TransitReturnCatalog.lean"


def graph(stop: int) -> tuple[list[Trace], list[tuple[int, int]]]:
    nodes = [(i, 0, 0) for i in range(stop)]
    indices = {s: i for i, s in enumerate(nodes)}
    edges = []
    for t, a, b in nodes:
        if b.bit_count() % 2 == 1:
            edges.append((0, 0))
            continue
        mask = (1 << t) - 1
        # The exclusive prefix parity of b is the drive of a new low cell.
        u = sum(((b & ((1 << j) - 1)).bit_count() & 1) << j for j in range(t))
        out = []
        for v in (u, u ^ mask):
            q = t, v, v | a
            if q not in indices:
                indices[q] = len(nodes)
                nodes.append(q)
            out.append(indices[q])
        edges.append(tuple(out))
    return nodes, edges


def catalog() -> str:
    nodes, edges = graph(64)
    assert len(nodes) == 2623
    words = [p | a << 6 | b << 69 | j << 132 | k << 144
             for (p, a, b), (j, k) in zip(nodes, edges)]
    entries = []
    for i in range(0, len(words), 64):
        chunk = sum(w << (156 * j) for j, w in enumerate(words[i:i + 64]))
        entries.append(f"  | {i // 64} => 0x{chunk:x}")
    data = "\n".join(entries)
    return f'''import Rule30.Plan.Packed

/-!
Generated with transit_return_bound.py. Each record contains a 6-bit
duration, two 63-bit signals and two 12-bit child indices. The first
64 records contain the zero signals at every duration. Every recorded
edge that can occur is verified by TransitReturnClosure.
-/
namespace Rule30.Transit.ReturnTrace.Catalog

def count := {len(nodes)}

private def block : Nat → Nat
{data}
  | _ => 0

def record (i : Nat) := block (i/64) >>> (156*(i%64))
def ticks (i : Nat) := record i &&& 63
def a (i : Nat) := (record i >>> 6) &&& Plan.Packed.ones 63
def b (i : Nat) := (record i >>> 69) &&& Plan.Packed.ones 63
def child (i : Nat) (d : Bool) := (record i >>> (if d then 144 else 132)) &&& 4095

end Rule30.Transit.ReturnTrace.Catalog
'''


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = catalog()
    if args.write:
        CATALOG.write_text(text)
    elif text != CATALOG.read_text():
        raise RuntimeError("catalog differs from saved version")
    print("2,623 states for exterior returns at ticks 0 to 63")
