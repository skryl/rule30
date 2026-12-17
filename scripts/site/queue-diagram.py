"""Render the two simultaneous Queue probes from an ordinary Rule 30 run.

Run python3 scripts/site/queue-diagram.py [--check] after make orbit_fast.
"""
from argparse import ArgumentParser
from html import escape
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from research.forward.local import forward_local
from research.compass_queue.overview.compass_queue import encode, header
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program

OUT = ROOT / "docs" / "queue-readout.svg"
# Eleven ticks at constant moving offsets. The last row is the report.
LEFT = -54
WIDTH = 60
HEIGHT = 11


def panels():
    if not EXE.is_file():
        raise SystemExit("Build the independent sampler with make orbit_fast.")
    p = Program(("1", "0"))
    seed = encode(p, "1")
    trial = forward_local.observe(seed, len(p.rules), len(header(p)), 4)
    forward_local.validate(p, "1", trial)
    assert [e.seen for e in trial.events] == [35081, 293135, 2357522, 3143956]
    assert [e.value for e in trial.events] == [1, 1, 0, None]
    windows = [(t, t+LEFT, WIDTH) for e in trial.events
               for t in range(e.seen-HEIGHT+1, e.seen+1)]
    _, rows = sample(seed, windows)
    front = iter(trial.front_signals)
    rear_lag = 0
    pos = 0
    for j, e in enumerate(trial.events):
        idx = e.seen-trial.strip.p
        # Replay the actual motion recorded in bit 5, up to but excluding
        # the move on the sampled tick. Bit 4 stores the other probe.
        rear_lag += sum(v >> 5 for v in trial.tail[pos:idx])
        pos = idx
        panel = rows[j*HEIGHT:(j+1)*HEIGHT]
        a = -3-2*e.new_lag-LEFT
        b = -3-2*rear_lag-LEFT
        assert 0 <= b < b+2 <= a < a+1 < WIDTH
        raw = trial.tail[idx]
        for offset, pair in ((a, raw & 3), (b, (raw >> 2) & 3)):
            assert panel[-1][offset:offset+2] == ("00", "10", "01", "11")[pair]
        assert panel[-1][a:a+2] == "01"
        for early, late in zip(panel, panel[1:]):
            assert all(int(late[i]) == (int(early[i]) ^ (int(early[i+1]) | int(early[i+2])))
                       for i in range(WIDTH-2))
        phases = [next(front)[2] for _ in range(1 if e.value == 1 else 2)]
        assert phases == ([1], [1], [2, 1], [2, 4])[j]
        yield e, panel, a, b, phases
    assert next(front, None) is None


INK = "#102d46"
GRAY = "#435d70"
FRONT = "#047665"
REAR = "#a23f70"
BLUE = "#225ec6"
AMBER = "#9b5200"
SAND = "#fff0d9"
PALE = "#e9f1ff"


def render():
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1152" height="1090" '
           'viewBox="0 0 1152 1090" role="img" aria-labelledby="title desc">',
           '<title id="title">How Queue reads a bit it just wrote</title>',
           '<desc id="desc">The program alternates rules A and B. Starting from 1, '
           'A appends 1. B consumes it and appends 0. A consumes 0 and the queue empties. '
           'The same front pair 01 accompanies all four reports. The external reader '
           'identifies symbols from contact timing and never changes the cells.</desc>',
           '<rect width="1152" height="1090" fill="#ffffff"/>',
           '<g font-family="Arial, DejaVu Sans, sans-serif">']

    def label(x, y, words, size=20, color=INK, weight=400, anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" '
                   f'text-anchor="{anchor}" fill="{color}">{escape(str(words))}</text>')

    def box(x, y, w, h, fill, radius=0):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" '
                   f'fill="{fill}" rx="{radius}"/>')

    def bit(x, y, index):
        digit, ink, fill = (("1", INK, "#e7edf3"), ("1", BLUE, PALE), ("0", AMBER, SAND))[index]
        box(x, y, 42, 42, fill, 6)
        label(x+21, y+30, digit, 27, ink, 700, "middle")

    label(42, 53, "How Queue reads a bit it just wrote", 38, weight=700)
    label(42, 91, "A cyclic tag program and its input start in one finite patch. Only Rule 30 updates the cells.", 21, GRAY)
    box(42, 120, 1068, 98, "#edf4f7", 10)
    label(63, 152, "INPUT", 16, GRAY, 700)
    bit(64, 162, 0)
    label(186, 152, "PROGRAM", 16, GRAY, 700)
    label(186, 192, "A → B → A → …", 24, weight=700)
    label(459, 152, "REMOVE THE FIRST BIT ON EVERY STEP", 16, GRAY, 700)
    label(459, 192, "On 1, A adds", 21)
    bit(601, 162, 1)
    label(656, 192, "and B adds", 21)
    bit(786, 162, 2)
    label(846, 192, "On 0, add nothing.", 21)

    label(42, 265, "Rule 30 cells", 25, weight=700)
    label(563, 265, "Reader", 25, weight=700)
    label(801, 265, "Decoded queue", 25, weight=700)
    label(42, 294, "Time runs down", 17, GRAY)
    label(227, 294, "Rear pair", 17, REAR, 700)
    label(359, 294, "Front pair", 17, FRONT, 700)
    label(563, 294, "Contact phases", 17, GRAY)
    label(801, 294, "Before  →  After", 17, GRAY)

    for j, (e, panel, a, b, phases) in enumerate(panels()):
        y = 314+154*j
        box(42, y, 1068, 1, "#c5d6df")
        label(42, y+32, f"Tick {e.seen:,}", 21, INK, 700)
        label(522, y+32, "Front reads 01", 17, FRONT, 700, "end")
        top = y+45
        box(42, top, WIDTH*8, HEIGHT*8, "#eaf0f4")
        path = "".join(f"M{42+8*c} {top+8*i}h7v7h-7Z"
                       for i, bits in enumerate(panel) for c, d in enumerate(bits) if d == "1")
        svg.append(f'<path d="{path}" fill="{INK}"/>')
        for offset, color in ((a, FRONT), (b, REAR)):
            x = 42+8*offset
            svg.append(f'<rect x="{x-1}" y="{top+79}" width="17" height="10" '
                       f'fill="none" stroke="{color}" stroke-width="3"/>')
            svg.append(f'<path d="M{x+7} {top+91}l-7 9h14Z" fill="{color}"/>')

        label(563, y+61, " → ".join(map(str, phases)), 27, INK, 700)
        result = "Empty" if e.value is None else f"Read {e.value}"
        label(563, y+101, result, 21, GRAY)
        if j == 3:
            label(801, y+61, "Empty confirmed", 23, weight=700)
            label(801, y+101, "The cells keep evolving", 18, GRAY)
            continue
        bit(801, y+26, j)
        label(861, y+56, "→", 25, GRAY)
        if j == 2:
            label(907, y+56, "Empty", 23, weight=700)
        else:
            bit(908, y+26, j+1)
        action = ("A appends a new 1", "B reads it and appends 0", "A consumes the 0")[j]
        label(801, y+107, action, 20, INK, 500)

    box(42, 938, 1068, 130, "#edf4f7", 10)
    label(63, 975, "Why the pair alone cannot tell us when to stop", 23, INK, 700)
    label(63, 1007, "All four reports show 01. The reader counts movements and runs of zeros to find contacts.", 20, INK)
    label(63, 1038, "It decodes their timing modulo seven. The counts can grow without bound.", 20, INK)
    return "\n".join([*svg, "</g></svg>", ""])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        if OUT.read_text(encoding="utf-8") != render():
            raise SystemExit("Regenerate the Queue diagram")
        print("All four Queue windows agree with Rule 30 and the local reader")
    else:
        OUT.write_text(render(), encoding="utf-8")
