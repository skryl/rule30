"""Find and independently replay recurring four-cell Rule 30 programs.

A phase is a finite right exterior. Its least significant bit is the
neighbor of data bit zero. Each tick advances the exterior in a frame
moving right by one site. The search starts from the blank exterior and
prepends bits, identifying cyclic shifts of the same effective drive.
"""

from __future__ import annotations

from research import REPO_ROOT
import argparse
from collections.abc import Iterator, Sequence
from functools import cache
from pathlib import Path
from subprocess import run

from research.transit.actions.transit_actions import rank, step, unrank
from research.transit.factors.transit_factors import extend

ROOT = REPO_ROOT
PLANES = ROOT / "Rule30" / "TransitReturnPlanes.lean"
LANES = 4096
WIDTH = 73
TICKS = 64
Trace = tuple[int, int, int]


def controls(p: int, x: int) -> Trace:
    """Encode p ticks of the two signals a=cell 0 and b=cell 0 OR cell 1."""
    a = b = 0
    for t in range(p):
        a |= (x & 1) << t
        b |= int(bool(x & 3)) << t
        x ^= x >> 1 | x >> 2
    return p, a, b


def canonical(s: Trace) -> Trace:
    """Group together traces differing only in starting phase."""
    p, a, b = s
    for _ in range(1, p):
        a = (a >> 1) | ((a & 1) << (p - 1))
        b = (b >> 1) | ((b & 1) << (p - 1))
        s = min(s, (p, a, b))
    return s


def prepend(s: Trace) -> Iterator[tuple[int, Trace]]:
    p, a, b = s
    flip = b.bit_count() % 2
    if flip:
        a |= a << p
        b |= b << p
        p *= 2
    mask = (1 << p) - 1
    # Exclusive prefix XOR of the previous OR signal gives the new bit
    # trajectory when its starting value is zero.
    u = b << 1
    shift = 1
    while shift < p:
        u ^= u << shift
        shift *= 2
    u &= mask
    yield 0, (p, u, u | a)
    if not flip:
        # In a doubling, starting at one is a cyclic shift by p/2.
        v = u ^ mask
        yield 1, (p, v, v | a)


def representatives(ticks: int) -> Iterator[tuple[Trace, int]]:
    pending = [((1, 0, 0), 0)]
    seen = {pending[0][0]}
    for s, x in pending:
        yield s, x
        for bit, child in prepend(s):
            if child[0] > ticks:
                continue
            key = canonical(child)
            if key not in seen:
                pending.append((child, (x << 1) | bit))
                seen.add(key)


def find(ticks: int = TICKS) -> dict[bytes, int]:
    if ticks <= 0 or ticks & (ticks - 1):
        raise ValueError("expected a power of two")
    base = bytes(range(16))
    actions = [bytes(step(x, 4, s) for x in range(16)) for s in range(3)]
    forward = [bytes.maketrans(base, a) for a in actions]
    inverse = [bytes.maketrans(a, base) for a in actions]
    found = {}
    for (p, a, b), x in representatives(ticks):
        f = bytes(range(256))
        signals = [((a >> i) & 1) + ((b >> i) & 1) for i in range(p)]
        for s in signals * (ticks // p):
            f = f.translate(forward[s])
        for s in signals:
            found.setdefault(f[:16], x)
            # Moving the first letter to the end conjugates the table.
            f = inverse[s].translate(f).translate(forward[s])
            x ^= x >> 1 | x >> 2
        if len(found) >= LANES:
            break
    return found


def ordered(found: dict[bytes, int]) -> list[int]:
    return [found[bytes(unrank(4, k << 1))] for k in range(LANES)]


@cache
def library() -> tuple[int, ...]:
    return tuple(ordered(find()))


def compile_return(controller: Sequence[int], start: int,
                   register: Sequence[int]) -> tuple[int, int]:
    """Choose a 64-tick recurring physical program for a controller return.

    Return the 12-bit program key and its exterior as an integer, with
    bit zero at site 1. Shorter strips leave the extra slots unchanged.
    """
    if len(controller) * len(register) > 16:
        raise ValueError("at most four total controller and register cells")
    table = extend(controller, start, register)
    full = tuple(y + offset for offset in range(0, 16, len(table)) for y in table)
    code = rank(full) >> 1
    return code, library()[code]


def pack(programs: Sequence[int]) -> str:
    """Lean reads plane i, lane k as exterior bit i of the program for table k."""
    if len(programs) != LANES or any(x < 0 or x >= 1 << WIDTH for x in programs):
        raise ValueError("unexpected program array")
    planes = [sum(((x >> i) & 1) << k for k, x in enumerate(programs)) for i in range(WIDTH)]
    expression = ' |||\n'.join(f'  (0x{v:x} <<< {i * LANES})' for i, v in enumerate(planes))
    return f'''import Rule30.Plan.Packed

/-!
Generated with transit_return.py. The dictionary stores {WIDTH} planes with
{LANES} lanes apiece. TransitReturnCheck verifies every entry in the kernel.
-/
namespace Rule30.Controlled.Exact.Lift.Library

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def dictionary : Nat :=
{expression}

theorem dictionary.small : dictionary < 1 <<< ({WIDTH}*{LANES}) := by decide +kernel

end Rule30.Controlled.Exact.Lift.Library
'''


def replay(programs: Sequence[int], backend: str = "auto") -> str:
    """Use orbit_fast once, with 2*t blank bits between independent cones."""
    spacing = WIDTH + 4 + 2 * TICKS
    seeds, queries, expected = [], [], []
    for k, program in enumerate(programs):
        bits = format(program, f"0{WIDTH}b")[::-1]
        for x, y in enumerate(unrank(4, k << 1)):
            queries.append(f"{TICKS} {spacing * len(seeds)} {WIDTH + 4}\n")
            seeds.append(f"{x:04b}" + bits + "0" * (2 * TICKS))
            expected.append(f"{y:04b}" + bits)
    text = "".join(seeds) + "\n" + "".join(queries)
    result = run([ROOT / "orbit_fast", backend], input=text, capture_output=True,
                 check=True, text=True)
    name, *output = result.stdout.splitlines()
    if output != expected:
        raise RuntimeError("native Rule 30 replay failed")
    return name


if __name__ == "__main__":
    options = argparse.ArgumentParser()
    options.add_argument("--write", action="store_true", help="write the Lean program planes")
    options.add_argument("--backend", default="auto")
    args = options.parse_args()
    programs = library()
    print(f"{len(programs)} programs, maximum length {max(x.bit_length() for x in programs)}")
    planes = pack(programs)
    if args.write:
        PLANES.write_text(planes)
    elif PLANES.read_text() != planes:
        raise RuntimeError("programs differ from saved planes")
    print(f"All {LANES*16} physical runs match on {replay(programs, args.backend)}")
