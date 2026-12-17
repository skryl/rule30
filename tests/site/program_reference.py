"""Independent initial rows and forward checks for the program laboratory."""
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from research.general.accumulator import accumulator
from research.general.branches import branch
from research.general.clock_tiles import clock_tiles
from research.general.five_pulse import five_pulse
from research.forward.overview import forward_gate
from research.general.lookup import lookup
from research.general.orbits import orbits
from research.general.polynomials import polynomial
from research.general.programmable import programmable
from research.general.pulses import pulses
from research.general.routing_load import routing_load
from research.general.ruler import ruler
from research.general.chain import selector_chain
from research.general.control import toffoli_countdown
from research.general.rule30.rule30 import Row


def little(x, width):
    return format(x, f"0{width}b")[::-1]


def build(mode, word, state):
    if mode == "branch":
        table = {"X": (1, 0), "H": (0, 1), "C": (0, 0), "S": (1, 1)}
        return branch.encode([branch.stage(*(polynomial.UNIT*b for b in table[c]))
                              for c in word], state, repeats=2)
    if mode == "choose":
        seq = branch.compile_program([("x", "1"), ("1", "y")], dict(zip("xy", word)))
        return branch.encode(seq, state)
    if mode == "product":
        return polynomial.encode(polynomial.parse("x*y-z"), dict(zip("xyz", word)))[0]
    if mode == "add":
        return accumulator.encode(word, 3, state)[0]
    if mode == "router":
        data = routing_load.prepare(word, state)
        return Row(data, 10-len(data))
    if mode == "selector":
        return Row(selector_chain.seed(*map(int, word), 0).data[40:], -78)
    if mode == "pulses":
        t, a, b = map(int, f"{state:03b}")
        return Row(little(pulses.seed([a, b], t, word, (4, 36)), 73))
    if mode == "lookup":
        return Row(little(lookup.seed(state), 16))
    if mode in ("single", "paired"):
        return Row(little(programmable.word(mode == "paired", int(word, 16), f"{state:05b}"), 48))
    if mode == "digits":
        return ruler.SEED
    if mode == "chain":
        return selector_chain.seed(*map(int, word), 3)
    if mode == "forward":
        return forward_gate.encode(forward_gate.program(word[1::2], word[0::2]), state)
    if mode == "toffoli":
        return Row(toffoli_countdown.encode(int(word[1]), f"{state:04b}",
                                           "body" if word[0] == "B" else "exit"))
    if mode == "five":
        return Row(little(five_pulse.BLOCK[word] | (five_pulse.WORDS[state] << 2048), 2053))
    if mode == "tiles":
        blank = "".join(map(str, clock_tiles.seed(0, 0)))
        return Row("".join(map(str, clock_tiles.seed(*divmod(state, 2)))), 0, blank[::-1], blank)
    raise ValueError(mode)


if __name__ == "__main__":
    for ex in json.load(sys.stdin):
        args = ex["mode"], ex["word"], ex["state"]
        seed = build(*args)
        assert seed == Row(**ex["seed"]), args
        readings = ex["samples"]
        if ex["mode"] == "lookup":
            for i, (t, j, raw) in enumerate(readings[1:]):
                assert (t, j) == lookup.address(int(ex["word"], 16), i)
        _, values = orbits.sample(seed, [(t, j, len(s)) for t, j, s in readings])
        for (t, j, s), out in zip(readings, values):
            assert out == s, (args, t, j, s, out)
