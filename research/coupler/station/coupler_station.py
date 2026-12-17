"""Phase-11 Canal station with a single input one period of space to the east."""
from argparse import ArgumentParser

from research.coupler.causal.coupler_projection import advance, column
from research.coupler.wake.coupler_wake import WALL
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import SAFE

PLATE = 0x6049B8FF16
START = 0xB990E272FE45C9163E6E22F16
SENSE = 182
AT = 41
SOURCE = 88


def stages(bit):
    """Produce a sequence of finite upper bounds on the eastern prefix."""
    horizon = 74 if bit else 104
    width = AT
    words = {PLATE + (bit << 40)}
    for t in range(horizon+1):
        fixed = width-6
        base = min(words) % (1 << fixed)
        if any(z % (1 << fixed) != base for z in words):
            raise AssertionError("bad base")
        yield fixed, base, tuple(z >> fixed for z in sorted(words))
        p = (11+t) % 13
        if t == horizon:
            if bit:
                allowed = SAFE
                for j in range(p):
                    allowed = advance(allowed, j, 11)
                if width < 11 or any(z % 2048 not in allowed for z in words):
                    raise AssertionError("failed lock")
            elif column(0, p) or any(not (z & 1) for z in words):
                raise AssertionError("failed contact")
            return
        if not column(0, p) and any(z & 1 for z in words):
            raise AssertionError("early contact")
        words = advance(words, p, width)
        diff = 0
        reference = min(words)
        for z in words:
            diff |= z ^ reference
        if diff:
            width = min(width, (diff & -diff).bit_length()-1+6)
            words = {z % (1 << width) for z in words}


def emit():
    """Emit the table declarations in CouplerStationTable.lean."""
    for bit, name in enumerate(("zero", "one")):
        table = ["⟨%d,0x%x,[%s]⟩" % (k, v, ",".join(map(str, s)))
                 for k, v, s in stages(bit)]
        print(f"def {name} : Stage := {table[0]}")
        print(f"def {name}Path : List Stage :=\n  [" + ",\n   ".join(table[1:]) + "]\n")


def replay(bit, backend="auto", *, veto=False):
    """Run the one-bit ordinary pair, optionally editing the late control site."""
    data = START ^ (bit << (SOURCE-1))
    seed = Row(f"{data:0100b}"[::-1], 1, WALL, "0")
    queries = [(t, 0, 42) for t in range(420)]
    mode, rows = sample(seed, queries, backend, flip=(SENSE, AT) if veto else None)
    first = next((t for t, w in enumerate(rows) if w[:2] == "01"), None)
    return mode, int(rows[SENSE][1:41][::-1], 2), int(rows[SENSE][41]), first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true")
    if parser.parse_args().table:
        emit()
    else:
        for v in (0, 1):
            print("input", v, *replay(v))
            print("diagnostic flip", *replay(v, veto=True))
