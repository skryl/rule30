"""Assemble new Canal stations in blank space before a scheduled return."""
from argparse import ArgumentParser

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, WALL
from research.watch_head_canal.chime.watch_head_canal_chime import POSITIVE, NEGATIVE, SITES, FLAG
from research.watch_head_canal.parity.watch_head_canal_parity import fit_trace
from research.watch_head_canal.study_return.watch_head_canal_return import signature


def install(t, high):
    """Prepare the finite input. Site 1 holds the lowest packed bit."""
    if t < 0:
        raise ValueError("nonnegative preparation time required")
    stop = 41*(t+13)
    width = stop+41-t
    end = (WALL*((stop-t+532)//533))[:stop-t][::-1]
    seed = POSITIVE if high else NEGATIVE
    target = int(end[::-1], 2) | seed << (stop-t)
    start = fit_trace([0]*t, target, width)
    return Row(f"{start:0{width}b}"[::-1], 1, WALL)


def replay(t=128, high=True, backend="auto"):
    if t < 42:
        raise ValueError("use at least 42 ticks for a fresh site")
    row = install(t, high)
    depth = t+13
    edge = 41*depth
    new = (t-42)//41
    alarm = t+1169+129*depth
    windows = [(0, edge-41*new, 41*new+1), (t, 1, edge+41)]
    windows += [(t+170, edge+i, 1) for i in SITES]
    if high:
        windows += [(t+1168+129*j, -5, 41*(depth-j)+22)
                    for j in sorted(set([0, *range(1, new+1), depth]))]
    name, cells = sample(row, windows, backend)
    medium = (WALL*((edge+532)//533))[:edge][::-1]
    seed = POSITIVE if high else NEGATIVE
    assert cells[0] == "0"*(41*new+1)
    assert cells[1] == medium + f"{seed:041b}"[::-1]
    if high:
        assert "".join(cells[2:6]) == FLAG
        for (_, _, width), bits in zip(windows[6:], cells[6:], strict=True):
            assert bits == signature((width-22)//41)
    result = first(row, "000", alarm, backend, vertical=True)[1]
    assert result == (alarm if high else None)
    return name, len(row.data), new, result


def extent(t, backend="auto"):
    """Rightmost site of the matching interval through zero at each tick."""
    row = install(t, True)
    edge = 41*(t+13)
    _, rows = sample(row, [(u, 1, edge+41) for u in range(t+1)], backend)
    phases = ["".join(str(COLUMNS[-i % 533] >> p & 1) for i in range(1, 534))
              for p in range(13)]
    for u, raw in enumerate(rows):
        expected = (phases[u % 13]*((edge+573)//533))[:edge+41]
        mismatch = int(raw, 2) ^ int(expected, 2)
        yield len(raw) - mismatch.bit_length()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ticks", nargs="?", type=int, default=128)
    parser.add_argument("--front", action="store_true")
    opts = parser.parse_args()
    for high in (False, True):
        print("Input", int(high), "runner, patch width, new complete stations, first loss",
              replay(opts.ticks, high))
    if opts.front:
        for u, x in enumerate(extent(opts.ticks)):
            print("tick", u, "intact through", x, "completed stations", x//41)
