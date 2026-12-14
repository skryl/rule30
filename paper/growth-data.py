"""Export initial conditions and compiler constants. No simulated outputs."""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))

import capture
import diagonal
import nand_fuse
import right_memory
import nand_pair
import polynomial_latch
import recurrent_dual
import recurrent_program
import rewritten_tape
import round_trip
import wave_tape
import weighted


def returns(n):
    """Include a margin for the camera beyond the detector's full causal cone."""
    k, m = 6*n+10, 180*n+379
    j, end = 6*m+8-k, 1860*n+3910+51
    width = j + end + 601
    bits = round_trip.controller(width, k, m) % (1 << width)
    return [width, f"{bits:x}"]


def balance(word):
    # Extra periods give a 629-site margin on each side of the visible detector.
    x, _, end, _ = polynomial_latch.assemble(weighted.product(word, word), 40)
    return [end, f"{x:x}"]


def station(target, shift):
    query = capture.Query(tuple(map(int, target)), shift, 3)
    source = capture.Station(query.cutoff)
    left = -source.first-620
    initial = source.assemble(capture.source_at(query.start), left)
    # Only the receiver start and the register layout, no sampled values.
    return [source.origin, query.cutoff, source.first, f"{initial:x}"]


def commands(book):
    return [f"{book[a, b]:x}" for a in (0, 1) for b in (0, 1)]


data = {
    "base": diagonal.BASE,
    "gates": diagonal.GATES,
    "fusePackets": [nand_fuse._packet("triples", f"{v:03b}") for v in range(8)],
    "markerTail": "".join(map(str, right_memory.clock())),
    "stations": [[station(f"{i:02b}", k) for k in range(4)] for i in range(4)],
    "pairPackets": nand_pair.PACKETS,
    "twice": commands(rewritten_tape.COMMAND),
    "wave": commands(wave_tape.COMMANDS),
    "waveLeft": wave_tape.LEFT,
    "dualCode": recurrent_dual.COMMANDS,
    "dualAdjust": recurrent_dual.ADJUST,
    "dualData": f"{recurrent_dual.BASE:0256b}"[::-1],
    "dualClock": recurrent_program.CLOCK,
    "dualDock": recurrent_program.DOCK[::-1],
    "returns": [returns(n) for n in range(2)],
    "balances": {w: balance(w) for w in ("+-", "-+", "++", "--")},
}
(root / "docs" / "growth-data.mjs").write_text(
    "// Initial rows and compiler tables from paper/growth-data.py.\n" +
    "".join(f"export const {k}={json.dumps(v, separators=(',', ':'))};\n" for k, v in data.items()))
