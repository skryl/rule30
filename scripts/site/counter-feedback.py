"""Rebuild the local Rule 30 rows for the binary counter replay."""
from argparse import ArgumentParser
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))

from research.general.orbits.orbits import sample
from research.penta_toll_swift.overview.penta_toll_swift import PERIOD
from research.penta_toll_swift.bounce.penta_toll_swift_boot_down import REFLECT
from research.penta_toll_swift.bounce.penta_toll_swift_boot_packet import header
from research.penta_toll_swift.ripple.penta_toll_swift_boot_ripple import east
from research.penta_toll_swift.solo.penta_toll_swift_boot_solo import supply
from research.penta_toll_swift.ring.penta_toll_swift_ring import WARMUP, word
from research.general.rule30.rule30 import Row

# preset, first bit, sites after the first packet, number of digit pairs
cases = (
    ("bar", 0, range(12, 19), 7),
    ("blank", 0, [], 4),
    ("single", 1, [10], 4),
    ("pins", 0, [8, 11], 4),
    ("single30", 0, [30], 4),
)
START, WIDTH = -20, 52
OPEN = "// BEGIN measured rows\n"
CLOSE = "// END measured rows"


def capture(left, b, sites, pairs):
    row = Row(left+header(1, b)+east(sites), -len(left))
    turns = 2*pairs
    points = [(j*PERIOD, START, WIDTH) for j in range(turns+1)]
    points += [(j*PERIOD-WARMUP, 208, 13) for j in range(1, turns+1)]
    points += [(j*PERIOD+d, i, 1) for j in range(turns)
               for d, i in ((1, 5), (2, 5), (1, 2), (2, 3), (4, 3), (6, 0))]
    points.sort()
    assert row.start <= min(i-t for t, i, _ in points)
    data = dict(zip(points, sample(row, points)[1], strict=True))
    q = 1
    rows = []
    for j in range(turns+1):
        t = j*PERIOD
        s = data[t, START, WIDTH]
        r = int(s[4-START])
        assert s[-START:8-START] == header(q, r)
        if j:
            assert data[t-WARMUP, 208, 13] == word(r, q)
        if j < turns:
            assert data[t+1, 5, 1] == str(1-q*r)
            assert data[t+2, 5, 1] == str(q ^ r)
            assert data[t+1, 2, 1] == str(q*r)
            assert data[t+2, 3, 1] == str(1-q)
            assert data[t+4, 3, 1] == str((1-q)*(1-r))
            assert data[t+6, 0, 1] == str(1-r)
        rows.append(f"{int(s, 2):013x}")
        q = 1-q*r
    return rows


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    module = root/"docs"/"counter-feedback.mjs"
    left = supply(2*max(n for _, _, _, n in cases)+1, "auto", REFLECT)
    lines = []
    for key, bit, sites, pairs in cases:
        rows = capture(left, bit, sites, pairs)
        lines.append(f"  {key}: {json.dumps(rows)}")
        print(key, len(rows), "windows", flush=True)
    body = "const captured = {\n"+",\n".join(lines)+"\n};\n"
    before, rest = module.read_text().split(OPEN)
    current, after = rest.split(CLOSE)
    if args.check:
        if body != current:
            raise SystemExit("Captured rows differ from the browser data")
    else:
        module.write_text(before+OPEN+body+CLOSE+after)


if __name__ == "__main__":
    main()
