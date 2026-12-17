"""Browser constants for the feedback circuits. No computed outputs."""
from pathlib import Path
import json
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))

from research.general.echo_path import echo_path
from research.general.live_feedback import live_feedback
from research.general.mini import mini
from research.general.packet_target import packet_target
from research.quick.choice import quick_choice
from research.quick.composition import quick_composition
from research.quick.study_return import quick_return
from research.quick.clock import quick_clock
from research.general.twin_nand import recurrent_twin
from research.general.sensor_synth import sensor_synth
from research.watch.program import watch_program
from research.watch.store import watch_store
from research.watch.load import watch_load
from research.watch.dual import watch_dual
from research.watch.banks import watch_banks
from research.watch.unary import watch_unary
from research.general.watched import watched
from research.quad.station import quad_station
from research.general.radial_mux import radial_mux
from research.quick.dispatch import quick_dispatch
from research.general.switch_chain import switch_chain


def digits(s):
    return "".join(map(str, s))


def left_bits(pair):
    value, width = pair
    return f"{value:0{width}b}"[::-1]


data = {
    "stationWall": left_bits(quad_station.controller(16)),
    "stationMark": left_bits((quad_station.MARK, 26)),
    "radialWall": left_bits(radial_mux.controller(15)),
    "radialMiddle": radial_mux.MIDDLE,
    "dispatch": [quick_dispatch.table(g, h) for h in range(16) for g in range(16)],
    "switchWords": switch_chain.WORDS,
    "switchPatch": left_bits((switch_chain.PATCH, 155)),
    "switchTile": f"{switch_chain.TILE:076b}",
    "prelude": watch_dual.RINSE,
    "readers": watch_dual.READERS,
    "freshReaders": watch_dual.THIRD,
    "drive": watch_dual.DRIVE,
    "stash": watch_banks.TEMPLATE,
    "router": watch_banks.ROUTER,
    "polls": watch_banks.POLLS,
    "returnBank": watch_banks.TRANSFER,
    "unary": watch_unary.LAYOUT,
    "blockRead": watch_unary.RELEASE,
    "blockEnd": watch_unary.FINAL,
    "blockSample": watch_unary.SAMPLE,
    "zone": sorted(watched.ZONE),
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
    "// Initial conditions and compiler tables from scripts/site/controller-data.py.\n" +
    "".join(f"export const {key}={json.dumps(data[key], separators=(',', ':'))};\n" for key in data))
