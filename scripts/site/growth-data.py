"""Export initial conditions and compiler constants. No simulated outputs."""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))

from research.general.capture import capture
from research.general.echo_path import echo_path
from research.general.fork_loop import fork_loop
from research.general.packet_diagonal import packet_diagonal
from research.general.coupled_read import recurrent_couple
from research.general.sensor_orbit import sensor_orbit
from research.general.watched import watched
from research.general.growing_word import diagonal
from research.general.nand_fuse import nand_fuse
from research.general.right_memory import right_memory
from research.general.nand_pair import nand_pair
from research.general.polynomial_latch import polynomial_latch
from research.general.dual_tape import recurrent_dual
from research.general.recurrent_program import recurrent_program
from research.general.rewritten_tape import rewritten_tape
from research.general.round_trip import round_trip
from research.general.wave_tape import wave_tape
from research.general.weighted import weighted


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


def sensor(mode):
    # Include the 72 rescan decisions and a margin for the entire 381-cell detector.
    c = sensor_orbit.SensorCompiler(373*(20 if mode else 72)+600)
    x = c.left(mode)
    prefix = f"{x:0{c.width}b}"
    watch = f"{c.path(x, mode) % 2**380:0380b}" + "1"
    return prefix, watch


def fork():
    c = fork_loop.ForkCompiler(30+4*333+640)
    return f"{c.source([], 0):0{c.width}b}"


def packet(x, code):
    # One 456-bit block in physical order. Only the first one uses x.
    r = packet_diagonal.seed(x, [code])
    return f"{r % 2**456:0456b}"[::-1]


data = {
    "watchWall": watched.WALL,
    "watchOpcodes": watched.GATES,
    "silent": sorted(watched.ZONE),
    "sensor": [sensor(k) for k in range(2)],
    "forkPrefix": fork(),
    "couple": recurrent_couple._background(),
    "echoCodes": echo_path.CODES,
    "echoCommands": [list(echo_path._instructions([echo_path.table(f"{i:04b}")])) for i in range(16)],
    "boundary": [[packet(x, i) for i in range(4)] for x in range(2)],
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
    "// Initial rows and compiler tables from scripts/site/growth-data.py.\n" +
    "".join(f"export const {k}={json.dumps(v, separators=(',', ':'))};\n" for k, v in data.items()))
