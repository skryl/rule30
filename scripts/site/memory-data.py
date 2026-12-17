"""Copy seed constants into the lab. Checkpoints are computed from Rule 30 in JS."""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))

from research.collision.dot import collision_dot
from research.general.coupled import coupled
from research.general.recurrent import recurrent_flow
from research.general.routed_tape import routed_tape
from research.general.tapped import tapped
from research.general.trit_latch import trit_latch
from research.two.banks import two_banks
from research.general.routed_writes import routed_writes
from research.general.selective import selective

controls = [sum(((col >> op) & 1) << i for i, col in enumerate(coupled.COLUMNS))
            for op in range(4096)]
columns = [tapped.Controller(i) for i in range(3)]
trit = trit_latch.TRIT
data = {
    "twoBanks": [[code.bits, code.lag, code.mask] for code in (two_banks.COMPACT, two_banks.DIRECT)],
    "groundTape": routed_tape.ground(800),
    "encodedPairs": [routed_tape.OTHER, routed_tape.BLOCK],
    "trit": {
        "packets": [trit.packet(key) for key in ("swap01", "swap12", "merge")],
        "states": trit.states,
        "tail": [list(trit.commands).index(key) for key in trit.programs()[(0, 1, 0)]],
        "edge": [trit_latch.left(216*m, 1024)[:1024][::-1] for m in range(10)],
    },
    "transfer": {"fixed": recurrent_flow.load(0, 0).data, "left": recurrent_flow.LEFT},
    "tapCodes": [[c.rail.depths[c.i:c.i+4], list(vars(c.code).values())] for c in columns],
    "dotPackets": collision_dot.PACKETS,

    "addressCodes": [p[:4] for p in selective.PROGRAMS],
    "arithmeticCodes": controls,
    "transferPrefix": routed_writes.seed(0, 0, 24).data,
}
(root / "docs" / "memory-data.mjs").write_text(
    "// Physical program constants from scripts/site/memory-data.py.\n" +
    "".join(f"export const {k}={json.dumps(v, separators=(',', ':'))};\n" for k, v in data.items()))
