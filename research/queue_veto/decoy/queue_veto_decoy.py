"""Compare true and false singleton slots, then test the outgoing cell."""
from itertools import product

from research.general.orbits.orbits import first, sample
from research.queue_veto.front.queue_veto_front import install, source
from research.queue_veto.parity.queue_veto_parity import PROGRAM
from research.queue_veto.uniform.queue_veto_uniform import compile_row
from research.queue_veto.wire.queue_veto_wire import age
from research.general.rule30.rule30 import binary


def compare(label):
    """Independent queue replay, including one renewal on the live branch."""
    label = binary(label) or "0"
    cells, m, entry, _, _ = install(label)
    epoch = 2 << len(cells)
    slot = entry-epoch
    signal = age(m, "0")-epoch
    stop = age(m+1, "")-epoch
    active = source(label)+slot
    states = list(PROGRAM.states(cells, m+2))
    times = [age(i, tape)-epoch for i, (_, tape) in enumerate(states)]
    if not (0 < slot < epoch and signal < stop and active == times[m]):
        raise AssertionError("bad slot")
    if label.count("1") % 2:
        if signal in times or stop in times or times[-1] <= stop:
            raise AssertionError("genuine command in decoy slot")
    elif times[m:] != [signal, stop]:
        raise AssertionError("lost true slot")
    return signal, stop, active


def veto(label, backend="auto"):
    """Replay the release spot and its one-cell veto on the shorter sender."""
    label = binary(label) or "0"
    row, _, date, origin, due = compile_row(label)
    flight = len(label)+6
    t, i = date-flight, origin+flight
    mode, (values,) = sample(row, [(t, i-3, 6)], backend)
    flag = label.count("1") % 2
    if values != ("000100" if flag else "000001"):
        raise AssertionError("wrong outgoing triple")
    clean = first(row, "01", due+15, backend)[1]
    changed = first(row, "01", due+15, backend, flip=(t, i))[1]
    if (clean, changed) != ((None, due) if flag else (due, None)):
        raise AssertionError("veto mismatch")
    return mode, clean, changed


if __name__ == "__main__":
    for size in range(1, 5):
        for letters in product("01", repeat=size):
            key = "".join(letters)
            print(key, *compare(key), *veto(key))
