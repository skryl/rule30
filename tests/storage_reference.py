"""Check every displayed window in the readback demos with an independent encoding."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import actions
import channel
import nand_store
import orbits
import phase_memory
import recurrent_bank
import ruler
import seven
from rule30 import Row
from wire import B


def expected(mode, word, state):
    if mode == "store":
        text, address = word.split("/")
        m = len(text)
        start = nand_store.encode(text, state)
        return Row(nand_store.sites(start, m), -6*m)
    if mode == "reread":
        return ruler.SEED
    if mode == "bank":
        return recurrent_bank.seed(*map(int, word), 24)
    if mode == "actions":
        return Row(f"{actions.row(state):030b}"[::-1])
    if mode == "seven":
        return seven.seed(seven.conjunction(), tuple(map(int, word)))
    if mode == "signed":
        patch = phase_memory.full_phase(int(word))
        return Row(patch+phase_memory.RUN, -len(patch), B[::-1], B)
    raise ValueError(mode)


for trace in json.load(sys.stdin):
    mode, word, state = (trace[k] for k in ("mode", "word", "state"))
    seed = expected(mode, word, state)
    assert seed == Row(**trace["seed"]), (mode, word, state, "seed")
    windows = [(t, x, len(s)) for t, x, s in trace["samples"]]
    if trace["flip"] or seed.right == "0":
        readings = channel.observe(seed, windows, tuple(trace["edit"]) if trace["flip"] else None)
    else:
        _, readings = orbits.sample(seed, windows)
    for (tick, site, shown), actual in zip(trace["samples"], readings, strict=True):
        assert shown == actual, (mode, word, state, tick, site, shown, actual)
