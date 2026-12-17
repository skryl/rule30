"""A fixed lower patch and one literal input wire in the Flare Drain example."""
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_switch.compass_queue_flare_switch import KEY
from research.compass.tally.compass_tally import evolve
from research.cyclic.scan_twin.cyclic_scan_twin import validate
from research.hidden_tile.holly.hidden_tile_holly import word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

UPPER = 0x882d840eeb645526966235acb2af44b304df181c815dfa181bc3
BASE = 1355
TAPS = (204, 203, 201, 200, 198)
EDIT = ((3, 203), (21, 200), (33, 200), (57, 198))


@lru_cache(maxsize=1)
def lower():
    ribbon = "".join(bit(37+i-1494) for i in range(9, 1494))+word(KEY, 17)
    for t in reversed(range(156)):
        x = evolve(UPPER, t)
        strip = [(x >> 1) & 1, x & 1]
        for v in reversed(ribbon[1:]):
            strip.append(int(v) ^ (strip[-1] | strip[-2]))
        ribbon = "".join(map(str, reversed(strip[2:])))
    return ribbon


def install(b):
    if b not in (0, 1):
        raise ValueError("expected the third input bit")
    return Row(lower()+word(UPPER ^ (b << 201), 208), 9, LEFT)


def replay(b, edit=None, backend="auto"):
    if edit is not None and (b or edit not in EDIT):
        raise ValueError("diagnostics start on the active branch")
    flip = None if edit is None else (edit[0], BASE+sum(edit))
    windows = [(t, -2, 4) for t in range(3500)]
    windows += [(156, 1494, 18)]
    windows.sort()
    mode, raw = sample(install(b), windows, backend, flip=flip)
    validate(raw[157], word(KEY, 17)+str(int(bool(b or edit))), "decision")
    del raw[157]
    first = next((i for i, w in enumerate(raw) if w == "0011"), None)
    validate(first, None if b or edit else 3175, "first alarm")
    return mode, first


if __name__ == "__main__":
    for value, change in [(0, None), (1, None)]+[(0, e) for e in EDIT]:
        print(value, change, replay(value, change))
