"""Export program constants for the browser. No output readings are included."""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))

from research.general.clock_tiles import clock_tiles
from research.general.five_pulse import five_pulse
from research.forward.overview import forward_gate
from research.general.programmable import programmable
from research.general.ruler import ruler
from research.general.chain import selector_chain
from research.general.control import toffoli_countdown

data = {
    "banks": programmable.PROGRAMS,
    "gate": ruler.GATE,
    "array": clock_tiles.TILE,
    "taps": clock_tiles.TAPS,
    "start": selector_chain.seed(0, 0, 0).data,
    "words": five_pulse.WORDS,
    "pulse": five_pulse.BLOCK,
    "paths": forward_gate.WORDS,
    "tiles": [forward_gate.A, forward_gate.B],
    "ctrl": {g: toffoli_countdown.unpack(x, 123)
             for g, x in toffoli_countdown.CONTROLLER.items()}
}
(root / "docs" / "return-data.mjs").write_text(
    "// Generated from the search and proof constants by scripts/site/return-data.py\n" +
    "".join(f"export const {k}={json.dumps(v, separators=(',', ':'))};\n"
            for k, v in data.items()))
