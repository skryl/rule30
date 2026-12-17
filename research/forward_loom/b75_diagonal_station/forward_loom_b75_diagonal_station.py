"""A shared site-34 admission independent of the waiting state."""

from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import LABELS, OPEN, PERIOD, PHASES, WIDTHS, issue
from research.hidden_tile.holly.hidden_tile_holly import word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def upper(s, b, east=""):
    """Bits 0..27 encode s. Only site 34 depends on b."""
    if s not in range(3) or b not in (0, 1):
        raise ValueError("expected a live state and a bit")
    i = LABELS[s]
    data = word(PHASES[i] & ((1 << 28)-1), 28) + word(36, 6) + str(int(b)) + word(496, 13208) + east
    if not data.startswith(word(PHASES[i], WIDTHS[i])):
        raise AssertionError("incompatible register")
    return data


def replay(s, b, east="", backend="auto"):
    target = "01001101"
    west = issue(target, backend)
    x = Row(west + upper(s, b, east), -len(west))
    k = (2, 24, 35)[s]
    points = [(0, 34, 1), (12972+k, 200+k, 1),
              (PERIOD, -len(target), len(target)+max(WIDTHS)),
              (PERIOD+7, 17, 1), (PERIOD+8, 17, 1)]
    engine, (pin, port, packet, data, enable) = sample(x, points, backend)
    j = OPEN[LABELS[s]][b]
    if pin != str(int(b)) or port != pin or data != pin or enable != "1":
        raise AssertionError(("path", s, b, pin, port, packet, data, enable))
    if not packet.startswith(target + word(PHASES[j], WIDTHS[j])):
        raise AssertionError(("output", s, b, packet))
    return engine, port, j, data+enable


if __name__ == "__main__":
    for state in range(3):
        for payload in (0, 1):
            key, value, label, pair = replay(state, payload)
            print(f"{key} state={state} x34={payload} port={value} label={label} x17={pair}")
