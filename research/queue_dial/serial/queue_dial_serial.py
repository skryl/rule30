"""Single-orbit diagnostics on the shortened Bobbin Mark to Flare link."""
from itertools import product

from research.bobbin.lace_mark.bobbin_lace_mark import command, load
from research.general.orbits.orbits import first, sample
from research.queue_dial.lead.queue_dial_lead import compile_row
from research.queue_dial.weft.queue_dial_weft import crossing, table
from research.general.rule30.rule30 import binary


def replay(x, y, edits, backend="auto"):
    """Step through optional changes on one trajectory, without restarting."""
    edits = binary(edits)
    if len(edits) > 5*len(x)+1:
        raise ValueError("too many interventions")
    row, t, j, due = compile_row(x, y, load(x, y))
    now, a = t+28, j-19
    flag = int(command(x, y)[1][0])
    changes, windows, expected = [], [], []
    for i, switch in enumerate(map(int, edits)):
        point = now+156*i+134, a-78*i-66
        windows.append((*point, 1))
        expected.append(str(flag))
        if switch:
            changes.append(point)
            flag ^= 1
    # The shortened patch substitutes guaranteed later crossings for
    # the full clock's inaccessible exact moving rank.
    for m in [234*len(edits)+r for r in (78, 122, 156, 200)]:
        dt, dz, _ = crossing(m, table())
        windows.append((now+dt, a+dz, 1))
        expected.append(str(flag))
    pairs = sorted(zip(windows, expected))
    mode, actual = sample(row, [w for w, _ in pairs], backend, flips=changes)
    if actual != [b for _, b in pairs]:
        raise AssertionError(("wrong propagated bit", x, y, edits, actual))
    _, hit = first(row, "00", due+55, backend, site=2, vertical=True, flips=changes)
    if hit != (due if flag else None):
        raise AssertionError(("wrong stationary result", x, y, edits, flag, hit))
    return mode, hit, "".join(expected)


if __name__ == "__main__":
    for a, b in product("01", repeat=2):
        count = 0
        for sequence in product("01", repeat=6):
            backend, event, _ = replay(a, b, "".join(sequence))
            count += int(event is not None)
        print(a, b, backend, "first hits", count, "of 64")
