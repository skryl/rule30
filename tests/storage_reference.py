"""Check every displayed window in the readback demos with an independent encoding."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import actions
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
    from collision import B as block
    if mode == "banks":
        import two_banks as banks
        code = banks.DIRECT if word == "50" else banks.COMPACT
        return Row(banks.State(*map(int, f"{state:06b}")).word(code))
    if mode == "address":
        from selective import State
        return Row(State(*map(int, f"{state:06b}")).line(int(word, 16)))
    if mode == "sequence":
        from sequencer import encode
        return Row(encode(tuple(map(int, f"{state:04b}")), int(word))[1:])
    if mode == "coupled":
        import coupled
        return Row(coupled.state(int(word, 16), state // 4, state % 4))
    if mode == "send":
        from routed_writes import seed
        return seed(*map(int, word), 24)
    if mode == "tape":
        from routed_tape import window
        pairs = [tuple(map(int, p)) for p in word.split("/")]
        return window(state//2, state%2, pairs, extra=800)
    if mode == "flow":
        import recurrent_flow
        return recurrent_flow.load(*map(int, word))
    if mode == "scale":
        return ruler.SEED
    if mode == "archive":
        from fanout import code
        return code(1).encode(word)
    if mode in ("nor", "relay", "choice"):
        return Row("1")
    if mode == "alarm":
        import trit_latch as latch
        m = latch.TRIT
        commands = tuple({"A": "swap01", "B": "swap12", "M": "merge"}[c] for c in word)
        program = commands + m.programs()[(0, 1, 0)]
        material = "".join(m.packet(c) for c in reversed(program)) + m.states[state]
        t = 216*len(program)
        return Row(latch.left(t, 1024)[::-1] + material, 1-t-1024)
    if mode in ("match", "collision", "dot"):
        import collision_chain
        import collision_memory
        import collision_dot
        *d, x, y = word.split("/")
        pairs = list(zip(map(int, x), map(int, y)))
        n = len(pairs)
        if mode == "dot":
            raw, center, horizon = collision_dot.initial(list(map(int, d[0])), pairs)
            return Row(f"{raw:0{2*horizon+400}b}"[::-1], -center)
        if mode == "match":
            raw, center = collision_memory.initial(list(map(int, d[0])), pairs, 400)
            left = 1248*n
            right = 156*(5*n+1)
        else:
            raw, center = collision_chain.initial(pairs, 400)
            left, right = 0, 156*n
        width = left+right
        middle = raw >> (center-left) & ((1 << width)-1)
        return Row(f"{middle:0{width}b}"[::-1], -left, block[::-1], block)
    raise ValueError(mode)


for trace in json.load(sys.stdin):
    mode, word, state = (trace[k] for k in ("mode", "word", "state"))
    seed = expected(mode, word, state)
    if mode == "dot":
        source = Row(**trace["seed"])
        assert orbits.cone(source, seed.start, seed.start+len(seed.data)) == seed.data
    else:
        assert seed == Row(**trace["seed"]), (mode, word, state, "seed")
    windows = [(t, x, len(s)) for t, x, s in trace["samples"]]
    edit = tuple(trace["edit"]) if trace["flip"] else None
    _, readings = orbits.sample(seed, windows, flip=edit)
    for (tick, site, shown), actual in zip(trace["samples"], readings, strict=True):
        assert shown == actual, (mode, word, state, tick, site, shown, actual)
