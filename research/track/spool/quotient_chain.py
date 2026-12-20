"""Search a repeating chain of adjacent high-to-low raw transfers.

All 2388 histories are propagated together. A finite-state search then
chooses common windows for the two pulse histories. The emitted Lean
certificate depends on those windows, not on the search procedure.
"""

from functools import cache

import numpy as np

from research import REPO_ROOT
from research.track.spool.quotient_field import LAST, WIDTH, flight, octave
from research.track.spool.quotient_window import _planes

# A map with label abc acts by (x,y) -> (x^a,y^b^(c&x)).
# Two labels encode the pulse-zero and pulse-one cases in that order.
# For transfer, retain the low shift a and the high dependence c.
PROJECT = 0b101101
WRITE = (1, 5, 33, 37)   # b=0 in both cases and c is the pulse decision


def _compose(f, g):
    """Composition of two maps, with g acting first."""
    return f ^ g ^ (((f & (g >> 2)) & 1) << 1)


def _both(f, g):
    return (_compose(f >> 3, g >> 3) << 3) | _compose(f & 7, g & 7)


def _profiles():
    """Prefix maps at every clock and address, including one extra ray."""
    data = np.zeros((WIDTH+1, LAST-7), dtype=np.uint8)
    end = np.full(WIDTH, LAST-8, dtype=np.int32)
    for pulse in (0, 1):
        history = flight(bool(pulse))[0][8-8*pulse:]
        state = np.zeros(WIDTH+1, dtype=np.uint8)
        for t, (word, n) in enumerate(history[:-1]):
            raw = np.unpackbits(np.frombuffer(word.to_bytes(320, "little"), dtype=np.uint8),
                                bitorder="little")
            r, s = raw[:WIDTH+1], raw[1:WIDTH+2]
            state ^= ((r | s) << 2) | ((r | (state >> 2)) << 1) | (1-r)
            data[:, t+1] |= state << (3-3*pulse)
            if n <= WIDTH+1:
                end[n-2:] = np.minimum(end[n-2:], t)
    # Coordinate -1 meets the following block's first address at clock
    # 1776+8. Projected maps compose by XOR on their a,c coefficients.
    data[0] ^= data[0, 1776]
    return data, end


@cache
def search():
    data, end = _profiles()
    # Projection 32 at the eastern seam closes a complete cycle. Start the
    # next block by age 12 so its previous bridge fits the same histories.
    seam = 32
    prior = {seam}
    parent = []
    choices = [tuple(_both(f, g) for f in WRITE) for g in range(64)]
    for i in reversed(range(WIDTH)):
        first = {}
        targets = [None]*64
        for t in range(int(end[i])+1):
            word = int(data[i+1, t])
            if targets[word] is not None:
                key = int(data[i, t]) & PROJECT
                if key not in first:
                    before, a = targets[word]
                    first[key] = before, a, t
            code = word & PROJECT
            if code in prior and (i < WIDTH-1 or t <= 4):
                for q in choices[word]:
                    targets[q] = code, t
        assert first
        prior = first.keys()
        parent.append(first)
    key = seam
    result = []
    for layer in reversed(parent):
        key, a, t = layer[key]
        result.append((a+8, t+8))
    assert key == seam
    return tuple(result)


def bridges():
    schedule = search()
    for i, (_, end) in enumerate(schedule):
        start = schedule[i-1][0] + 1776*(i == 0)
        assert 8 <= start <= LAST
        yield min(end, start), max(end, start)


@cache
def stream(pulse):
    """One complete period of (low, high, result), in execution order."""
    history, _ = flight(pulse)
    # Include the first cell of the following block. This makes the last
    # pair in the current block a direct Rule 30 read even at the seam.
    lower = octave.layers(1)[(30+8*pulse+26) % 34] >> 1193
    word = (history[0][0] << 1) | lower
    rows = []
    for _ in history:
        rows.append(word)
        word = octave.tick(word)
    seq = []
    for i, (s, t) in enumerate(search()):
        u = rows[s-8*pulse]
        v = rows[t-8*pulse]
        seq.append(((u >> (i+1)) & 1, (u >> i) & 1, (v >> i) & 1))
    return tuple(reversed(seq))


def _schedule(name, rows):
    first, last = zip(*rows)
    return f"def {name} : Schedule :=\n  ⟨{_planes(first)},\n   {_planes(last)}⟩\n"


def _maps(pulse, shifted):
    moving = list(bridges()) if shifted else search()
    history, _ = flight(pulse)
    pieces = [0, 0, 0]
    for i, (left, right) in enumerate(moving):
        state = 0
        k = i-int(shifted)
        for t in range(left, right):
            word, n = history[t-8*pulse]
            assert k+2 < n
            r = word >> (k+1) & 3
            step = 4*bool(r)+2*(r & 1)+(1-r % 2)
            state = _compose(step, state)
        assert state & (5 if shifted else 3) == (0 if shifted else pulse)
        for j in range(3):
            pieces[2-j] |= (state >> j & 1) << i
    return pieces


def _maps_check(name, key, shifted):
    parts = []
    for pulse in (0, 1):
        b = str(bool(pulse)).lower()
        v = f"(shifted (lane {b}))" if shifted else f"(lane {b})"
        form = ",".join(hex(x) for x in _maps(pulse, shifted))
        parts.append(f"""private theorem {name}{pulse} :
    build {key} 0 {v} 1780=⟨{form},full⟩ := by decide +kernel
""")
    ty = ("Copies (build link 0 (shifted (lane b)) 1780)" if shifted else
          "Writes (build slots 0 (lane b) 1780) b")
    parts.append(f"""theorem {name} : ∀b,{ty} := by
  intro b
  cases b
  · rw [{name}0]; exact ⟨rfl,rfl,rfl⟩
  rw [{name}1]; exact ⟨rfl,rfl,rfl⟩
""")
    return "\n".join(parts)


def _layout():
    parts = []
    for i in range(12):
        parts.append(f"""private theorem strip{i} : ∀r : Fin 199,Joined slots link (199*{i}+r.val) := by
  unfold Joined
  decide +kernel
""")
    parts.append("theorem windows : ∀i : Fin 2388,Joined slots link i.val := by\n  intro i")
    for i in range(11):
        parts.append(f"  by_cases e{i} : i.val < 199*{i+1}")
        parts.append(f"  · rw [show i.val=199*{i}+(i.val-199*{i}) by omega]")
        parts.append(f"    exact strip{i} ⟨_,by omega⟩")
    parts.append("  rw [show i.val=199*11+(i.val-199*11) by omega]")
    parts.append("  exact strip11 ⟨_,by omega⟩\n")
    return "\n".join(parts)


def lean():
    lines = ["""import Rule30.TrackSpoolQuotientFieldChainShift

/- Generated by research/track/spool/quotient_chain.py. -/
namespace Rule30.TrackSpool.Quotient.Field.Chain
open Window

set_option maxHeartbeats 35000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 3000
""", _schedule("slots", search()), _schedule("link", bridges()),
        _maps_check("writes", "slots", False), _maps_check("copies", "link", True),
        _layout(), "end Rule30.TrackSpool.Quotient.Field.Chain\n"]
    return "\n".join(lines)


if __name__ == "__main__":
    (REPO_ROOT / "Rule30" / "TrackSpoolQuotientFieldChainCheck.lean").write_text(lean())
