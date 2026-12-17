"""Three literal inputs to an autonomous Rule 30 steering word.

The detector checks the five sites from -7 through -3 on every row.
The branch and decision dates are measured separately for validation.
Only the optional counterfactuals change a cell after initialization.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
import re

from research import REPO_ROOT
from research.general.orbits import orbits
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.quick_library.steer_word.quick_library_steer_word import advance, seed, trigger

FRAME = 0x169B1487C2FEC59F8E6C7594200000BF7C5E914570C75A50164D22CBDCDC994
PINS = (140, 142, 143)
FIELD = 133
HOLES = sum(1 << (j-FIELD) for j in PINS)
PATTERN = "10101"


def packed(name, width):
    """Read a packed table from LampSteerTable, entry zero at the low end."""
    path = REPO_ROOT / "Rule30" / "LampSteerTable.lean"
    match = re.search(r"def " + name + r" .*? :=\s*\(\((0x[0-9a-f]+) : Nat\)", path.read_text())
    if match is None:
        raise ValueError(f"missing table {name}")
    word = int(match.group(1), 16)
    if word >> (256*width):
        raise ValueError("table too long")
    return tuple(word >> (width*i) & ((1 << width)-1) for i in range(256))


PROGRAM = packed("program", 20)


def pins(a):
    return sum((a >> i & 1) << j for i, j in enumerate(PINS))


def image(g, a, high=0):
    """The entire positive word from physical site 49, least significant bit first."""
    if not (0 <= g < 256 and 0 <= a < 8 and high >= 0):
        raise ValueError("expected an eight-bit opcode, a three-bit input and a natural suffix")
    return FRAME | (PROGRAM[g] << FIELD) | pins(a) | (high << 448)


def trajectory(word, limit=36):
    """End at a trigger or a certified escape, returning the whole history."""
    states = []
    for _ in range(limit+1):
        states.append(word)
        if trigger(word):
            return states, True
        if word % 4 == 2:
            return states, False
        word = advance(word)
    raise ValueError("unexpected branch outside the proved range")


def branch(x):
    """Number of further rewrites, determined by the two evolved memory cells."""
    return 0 if x & 2 else (7 if x & 64 else 1)


def check(g, a, high=0):
    """Arithmetic check of every program, including the two diagnostic copies."""
    word = image(g, a, high)
    states, answer = trajectory(word)
    if answer != bool(g >> a & 1):
        raise ValueError(("wrong answer", g, a))
    n = len(states)-1
    if n < 29 or n != 29+branch(states[29]):
        raise ValueError(("wrong branch", g, a))
    if answer and states[-1] % 128 != 83:
        raise ValueError(("wrong positive marker", g, a))
    if any(w.bit_length() != word.bit_length()+10*i for i, w in enumerate(states)):
        raise ValueError("lost the end of the stored word")
    x = states[29]
    for toggle, want in [(2, bool(x & 2)), (64, branch(x) == 7)]:
        _, out = trajectory(x ^ toggle, limit=4)
        if out != want:
            raise ValueError(("wrong diagnostic", g, a, toggle))
    return states, answer


def validate():
    """Compare the independent paths to the proof witnesses after checking the runs."""
    witnesses = packed("routes", 8)
    if len(set(PROGRAM)) != 256 or any(code & HOLES for code in PROGRAM):
        raise ValueError("bad program field")
    if FRAME >> FIELD & 0xfffff:
        raise ValueError("the frame overlaps the programmable cells")
    counts = {29: 0, 30: 0, 36: 0}
    for g in range(256):
        late = 0
        for a in range(8):
            states, _ = check(g, a)
            n = len(states)-1
            counts[n] += 1
            if n == 36:
                late |= 1 << a
        if late != witnesses[g] or not 0 < late < 255:
            raise ValueError(("bad branch witness", g))
        for results in (g, g ^ 255):
            if results.bit_count() > 1 and not (results & late and results & ~late):
                raise ValueError(("missing path for repeated result", g))
    return counts


@dataclass(frozen=True)
class Reading:
    decision: int
    passes: int
    flags: str
    alarm: int | None
    column: int | None


def replay(g, a, high=0, ticks=750, backend="python"):
    """Sample a single unedited light cone, including every candidate alarm row."""
    states, answer = check(g, a, high)
    n = len(states)-1
    if ticks < 695:
        raise ValueError("sample through both possible first hits")
    windows = [(t, -7, 8) for t in range(ticks+1)]
    words = [(11*i, 49+i, w.bit_length()+1) for i, w in enumerate(states)]
    flags = (319, 79, 6)
    decision = (11*n+11, 46+n, 1)
    order = sorted(windows+words+[flags, decision])
    _, raw = orbits.sample(seed(states[0]), order, backend=backend)
    cells = dict(zip(order, raw))
    for slot, value in zip(words, states):
        if cells[slot] != f"{value:b}"[::-1]+"0":
            raise ValueError(("word mismatch", slot))
    bits = cells[flags][::5]
    if 29+(0 if bits[0] == "1" else 7 if bits[1] == "1" else 1) != n:
        raise ValueError(("wrong physical flags", bits, n))
    if int(cells[decision]) != answer:
        raise ValueError("the physical decision differs from the result")
    alarm = next((t for t, slot in enumerate(windows) if cells[slot][:5] == PATTERN), None)
    column = first("".join(cells[slot][-1] for slot in windows))
    if alarm != ({30: 581, 36: 695}[n] if answer else None):
        raise ValueError(("wrong first hit", g, a, alarm))
    if (column is not None) != answer:
        raise ValueError(("one-column discrepancy", g, a, column))
    return Reading(decision[0], n, bits, alarm, column)


def probe(g, a, site, high=0, backend="python"):
    """Reverse site 79 or 84 in a copy at tick 319, then start a fresh listener."""
    if site not in (79, 84):
        raise ValueError("choose a branch cell")
    x = image(g, a, high)
    windows = [(319, 79, 6)]+[(t, 0, 1) for t in range(319, 801)]
    _, (cells, *column) = orbits.sample(seed(x), windows, backend, flip=(319, site))
    want = cells[0] == "1" if site == 79 else cells[::5] == "01"
    seen = first("".join(column))
    if (seen is not None) != want:
        raise ValueError(("incorrect physical comparison", g, a, site))
    return None if seen is None else 319+seen


def compile_all():
    """Rediscover the program field without reading any proof witnesses.

    Iterate fields with three holes. Try all eight raw assignments.
    Prefer a balanced split between the short and long branches, breaking
    ties by the numerical field value.
    """
    best = [None]*256
    raw = [pins(a) for a in range(8)]
    for index in range(1 << 17):
        code = (index & 127) | ((index & 128) << 1) | ((index >> 8) << 11)
        word = FRAME | (code << FIELD)
        op = late = 0
        for a, p in enumerate(raw):
            states, value = trajectory(word | p)
            n = len(states)-1
            if n != 29+branch(states[29]) or value and states[-1] % 128 != 83:
                break
            op |= int(value) << a
            late |= int(n == 36) << a
        else:
            if not 0 < late < 255:
                continue
            # Favor both dates for a repeated result, and the long path for
            # a unique result. This selects one layout per truth table.
            if any(mask and (not (mask & late) or
                             mask.bit_count() >= 2 and not (mask & ~late))
                   for mask in (op, op ^ 255)):
                continue
            score = abs(late.bit_count()-4), code
            if best[op] is None or score < best[op]:
                best[op] = score
    if None in best:
        raise ValueError("incomplete family")
    return tuple(entry[1] for entry in best)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("op", type=lambda s: int(s, 0), nargs="?", default=0x96)
    cli.add_argument("--high", type=lambda s: int(s, 0), default=0)
    cli.add_argument("--check", action="store_true")
    cli.add_argument("--generate", action="store_true")
    cli.add_argument("--probes", action="store_true")
    args = cli.parse_args()
    if args.generate:
        if compile_all() != PROGRAM:
            raise ValueError("different opcode table")
        print("Reproduced all 256 layouts from 17 programmable bits.")
    elif args.check:
        for n, count in validate().items():
            print(f"{count} inputs reached the final comparison after {n} rewrites.")
    else:
        for a in range(8):
            print(f"Input {a:03b}", replay(args.op, a, args.high))
            if args.probes:
                for site in (79, 84):
                    print(f"    Probe at {site}", probe(args.op, a, site, args.high))


if __name__ == "__main__":
    main()
