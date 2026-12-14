"""Browser constants for the feedback circuits. No computed outputs."""
from pathlib import Path
import json
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))

import echo_path
import live_feedback
import mini
import packet_target
import quick_choice
import quick_composition
import quick_return
import quick_clock
import recurrent_twin
import sensor_synth
import watch_program
import watch_store
import watch_load


def digits(s):
    return "".join(map(str, s))


data = {
    "twoOutputs": quick_return.PROGRAMS,
    "compositions": quick_composition.CODES,
    "stopWall": digits(watch_program.WALL),
    "safe": sorted(watch_program.STABLE),
    "select": watch_program.COUNTS,
    "initial": watch_store.INITIAL,
    "passes": watch_store.PASSES,
    "addresses": watch_store.ADDRESSES,
    "packets": watch_store.PACKETS,
    "final": watch_store.FINAL,
    "routes": watch_load.ROUTES,
    "rinse": watch_load.RINSE,
    "loadSites": watch_load.ADDRESSES,
    "clock": quick_clock.BASE,
    "choice": quick_choice.BASE,
    "programs": [sensor_synth.compile_byte(i) for i in range(256)],
    "adder": f"{sensor_synth.ADDER:x}",
    "ops": {digits(state): s for state, s in live_feedback.PROGRAMS.items()},
    "moves": {name: list(live_feedback._commands(name)) for name in live_feedback.ROUTES},
    "states": [echo_path._bits(divmod(i, 2)) for i in range(4)],
    "twin": recurrent_twin.COMMANDS,
    "headers": [mini.header(divmod(i, 2), 1) for i in range(4)],
    "inverse": packet_target.INVERSE,
    "commands": [digits(packet_target.WORDS[i]) for i in range(4)],
    "path": digits(packet_target.PROFILE),
    "route": digits(packet_target.ROUTE),
    "relays": [digits(packet_target.relay(2-d)) for d in range(2)],
}

(root / "docs" / "controller-data.mjs").write_text(
    "// Initial conditions and compiler tables from paper/controller-data.py.\n" +
    "".join(f"export const {key}={json.dumps(data[key], separators=(',', ':'))};\n" for key in data))
