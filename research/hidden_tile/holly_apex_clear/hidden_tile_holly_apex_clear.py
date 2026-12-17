"""Force two generated bits low. The next successful launch retries the alarm."""

from functools import lru_cache
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.hidden_tile.holly_apex_retry.hidden_tile_holly_apex_retry import VALUES, PROBES, fields, table
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, board, compile
from research.tag_relay_apex.overview.tag_relay_apex_lift import ARRIVE, controls, supply
from research.tag_relay_apex.launch.tag_relay_apex_launch import pulse

AT, SITE = 541271, 175
COMMANDS = (("D", 12), ("I", 0), ("I", 1), ("I", 2))


@lru_cache(maxsize=None)
def _advance(allowed, boundary):
    """Propagate all admissible six-cell suffixes at a two-bit boundary."""
    results = []
    for v in range(64):
        if allowed >> v & 1:
            z = boundary | (v << 2)
            results.append((z ^ ((z >> 1) | (z >> 2))) & 63)
    diff = 0
    for w in results:
        diff |= results[0] ^ w
    keep = (diff & -diff).bit_length()-1 if diff else 6
    next_set = 0
    for w in results:
        for high in range(1 << keep):
            next_set |= 1 << ((w >> keep) | (high << (6-keep)))
    return next_set, keep


def _certificate(z, width, edges):
    allowed = (1 << 64)-1
    proof = 0
    for t, pair in enumerate(edges):
        if width < 2 or z & 3 != pair:
            raise AssertionError(("western boundary", t, width, z & 3, pair))
        allowed, keep = _advance(allowed, (z >> (width-2)) & 3)
        proof |= ((allowed << 3) | keep) << (67*t)
        width += keep-2
        z ^= (z >> 1) | (z >> 2)
    return z & ((1 << width)-1), width, proof


def certificates(i):
    """Regenerate the numeric Lean proof paths for one arriving Four shell."""
    face, edges = controls()
    bits = face+words()[0][i]
    prefix, width, first = _certificate(int(bits[::-1], 2), len(bits), edges[:36])
    if width <= 582:
        raise AssertionError("pin is beyond the certified edge")
    phase = ARRIVE[i]
    if not (prefix >> 582 & 1):
        if phase == 5:
            raise AssertionError("attempt already suppressed")
        return width, first, None
    q = 3 if phase == 5 else phase
    out, count, second = _certificate(prefix ^ (1 << 582), width, edges[36:])
    if count < WIDTHS[q] or out & ((1 << WIDTHS[q])-1) != PHASES[q]:
        raise AssertionError(("landing", phase, q, out, count))
    return width, first, second


def local(i, *, right="101", backend="auto"):
    """Clear phase-independent site +5 relative to the incoming Four register."""
    target = "11101101010101"
    west = supply(target, backend)
    row = Row(west+words()[0][i], -len(west), right=right)
    _, (pin,) = sample(row, [(36, 5, 1)], backend)
    edit = (36, 5) if pin == "1" else None
    p = ARRIVE[i]
    q = 3 if p == 5 else p
    _, (out,) = sample(row, [(443, -170-len(target), len(target)+WIDTHS[q])],
                       backend, flip=edit)
    if out != target+word(PHASES[q], WIDTHS[q]):
        raise AssertionError(("clear", i, pin, out))
    return int(pin), p, q


@lru_cache(maxsize=1)
def west(backend):
    """Every gate is enabled. The same west is used for every test."""
    y = ""
    for op, t in reversed(COMMANDS):
        code = compile(table(op, t, True))
        row = board(code, 0, y, backend=backend)
        y = row.data[:-WIDTHS[0]]
    return y


def replay(value=0, *, dropped=True, backend="auto"):
    """Both inputs have physical highs at the same two dates before either edit."""
    if value not in (0, 4):
        raise ValueError("use value 0 or 4")
    labels = ([4, 3, 2, 1] if value else [0, 13, 13, 15] if dropped else [0, 15, 15, 15])
    y = west(backend)
    p = VALUES.index(value)
    x = Row(y+word(PHASES[p], WIDTHS[p]), -len(y), right="1010")
    attempts = [(k*FULL_COST+AT, SITE) for k in range(2)]
    want = []
    for k, v in enumerate(labels):
        t = k*FULL_COST
        i = VALUES.index(v)
        pack = pulse(i)
        if fields(pack) != (v, v == 14, v == 15):
            raise AssertionError(("field", k, i))
        want.append((t, 0, word(PHASES[i], WIDTHS[i])))
        want.append((t+662, -645, pack))
        want.extend((t+2109+j, -884, b) for j, b in enumerate(
            "0111001" if v == 15 else "0111000"))
        want.extend((t+2109+j, -884, "1") for j in PROBES)
        if k < 2:
            want.append((*attempts[k], "1"))
    engine, seen = sample(x, [(t, j, len(w)) for t, j, w in want],
                          backend, flips=attempts if dropped else ())
    for (t, j, w), actual in zip(want, seen, strict=True):
        if actual != w:
            raise AssertionError((value, dropped, t, j, w, actual))
    return engine, labels


if __name__ == "__main__":
    for v in (0, 4):
        for loss in (False, True):
            name, path = replay(v, dropped=loss)
            print(name, "input", v, "clears", 2*int(loss), "labels", path, flush=True)
