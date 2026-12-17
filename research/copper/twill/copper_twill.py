"""Ordinary Rule 30 replay for reversible carry display and short Track scans.

The isolated display uses the proof's full Weft spacing. The optional scan
experiment shortens the delays between commands to fit in memory.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.copper.weft.copper_weft import pull
from research.forward_loom.switch.forward_loom_switch import KEY, PROFILE, build, invert, plate
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary

TABLE = {"11": (0, 1, 2), "00": (2, 1, 0), "10": (0, 2, 1), "01": (2, 0, 1)}
SWAP = (1, 0, 2)
ID = (0, 1, 2)


def commands(pair):
    f = TABLE[pair]
    return f, tuple(f.index(i) for i in range(3))


def sector(ops, raw=""):
    for op in reversed(ops):
        key = KEY[op]
        raw = invert(raw, 78)+plate(124-117, 117-len(key))+key
    return raw


def launch(raw, profile):
    return Row(raw+bits(profile, 10), 8+2717*(len(raw)//117)-len(raw))


@lru_cache(maxsize=4)
def field(pair):
    f, g = commands(pair)
    empty = 88*117  # Weft adds 22*4 idle operations before the restoration.
    east = sector(build([f]), plate(124-empty, empty))
    west = pull(sector(build([g])), 92*78)
    return west+east


def display(pair, state, profile=0, backend="auto"):
    row = launch(field(pair), PROFILE[state][profile])
    start = 8+2717*96
    used, data = sample(row, [(78*3+5, start-39*3, 1), (78*96, start-39*96+4, 1)], backend)
    if data != [pair[state], str(1-state)]:
        raise AssertionError(data)
    return used, data


def compact(word, mode, *, edit=False, backend="auto"):
    """Alphabet 0,1 with output equal to the carried control at each letter."""
    if not binary(word) or mode not in ("prefix", "broadcast", "local", "halt"):
        raise ValueError("expected a nonempty word and a Track mode")
    if mode == "broadcast" and word.count("1") > 1:
        raise ValueError("a broadcast permits one marker")
    if mode == "prefix" and word.count("1") % 2:
        raise ValueError("a legal prefix scan has even parity")
    script = [SWAP]+[SWAP if mode == "broadcast" and b == "1" else ID for b in word]
    age = 4*len(script)
    ops = build(script)+"ss"  # allow the Skein diagnostic swap
    samples = []
    for b in word:
        ops += build([SWAP if mode == "prefix" and b == "1" else ID])
        for lane in ("01", "10"):
            samples.append(len(ops)+3)
            ops += build(commands("00" if mode == "halt" else lane))
    row = launch(sector(ops), PROFILE[0][0])
    start = 8+2717*len(ops)
    pin = 78*age, start-39*age+4
    windows = [(78*j+5, start-39*j, 1) for j in samples]
    used, data = sample(row, windows, backend, flip=pin if edit else None)
    return used, tuple(a+b for a, b in zip(data[::2], data[1::2]))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word")
    p.add_argument("mode", choices=("prefix", "broadcast", "local", "halt"))
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for edited in (False, True):
        print("edited" if edited else "ordinary",
              compact(args.word, args.mode, edit=edited, backend=args.backend))
