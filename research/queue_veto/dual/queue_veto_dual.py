"""Exercise the OR receiver and moving head ray with short delays.

Pinned coordinates are from the exact full rank periods of the uniform
train. Use --full with native/queue_veto_front.cpp to recompute them all.
"""
import argparse

from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import first, sample
from research.queue_veto.front.queue_veto_front import survey as full_periods
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.uniform.queue_veto_uniform import DRIVE, backward
from research.general.rule30.rule30 import Row, binary


PINS = {"0": -22, "1": -28, "00": -50, "01": -39, "10": -53, "11": -49}


def compile_row(label, flight=32):
    """All gate stages are synthesized backwards. No tap search here."""
    label = binary(label) or "0"
    n = len(label)-1
    if flight <= 0:
        raise ValueError("positive flight required")
    launch = 7*n+11
    release = launch+9*n+10
    arrival = release+flight
    date = arrival+2
    links = date+1
    origin = 41*links+31
    offset = origin-date+2*flight+3
    floor = -41*(13-(PHASE+links-date) % 13)
    west_len = origin-date-floor-1+533
    target = (wall(PHASE)*((west_len+532)//533))[:west_len-30][::-1]
    target += f"{STOCK:030b}"[::-1]
    # OR of the two incoming cells. Its low-first three-cell prefix
    # 011 evolves to 10 in one tick, supplying both inverse drives.
    strip = backward(target, (2, 1))+"011"
    corridor = backward(strip, (0,)*flight)+"0"*(2*flight)
    board = backward(corridor, (3,))
    for pin in reversed(label[1:]+"0"):
        board = backward(board, DRIVE)+f"{24652+128*int(pin):016b}"[::-1]
    board += str(1-int(label[0]))
    packet = backward(board, (1,)*launch)+"1"
    if packet[:533] != wall(0)[::-1]:
        raise AssertionError("wrong western exterior")
    return Row(packet[533:], floor+1, wall(0), "0"), offset, release, origin, date+72+129*links


def check(label, backend="auto", *, all_rays=False):
    """Replay from initialization on each diagnostic and the clean row."""
    row, offset, release, origin, due = compile_row(label)
    pin = PINS[label]
    lag = (1-pin)//2
    flag = label.count("1") % 2
    date = release+34
    windows = [(t, offset+t+pin, 1) for t in range(release, release+lag+1)]
    windows.extend([(date-2, origin-2, 5), (date, origin-30, 31)])
    mode, values = sample(row, windows, backend)
    if "".join(values[:-2]) != "0"*lag+str(flag):
        raise AssertionError("bad head-ray history")
    if values[-2] != "011"+str(flag)*2:
        raise AssertionError("incorrect gate inputs")
    if int(values[-1][::-1], 2) != STOCK+(flag << 30):
        raise AssertionError("wrong OR output")
    _, hit = first(row, "01", due+15, backend)
    if hit != (None if flag else due):
        raise AssertionError("wrong clean report")
    for d in range(-64, 0) if all_rays else (pin,):
        t = release+(1-d)//2
        flip = (t, offset+t+d)
        _, (after,) = sample(row, [(date, origin-30, 31)], backend, flip=flip)
        if int(after[::-1], 2) != STOCK+(1 << 30):
            raise AssertionError(("failed veto", label, d))
        _, changed = first(row, "01", due+15, backend, flip=flip)
        if changed is not None:
            raise AssertionError(("false edited report", label, d, changed))
    return mode, pin, lag, hit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", metavar="EXECUTABLE")
    args = parser.parse_args()
    if args.full:
        rows = full_periods(args.full)
        if {label: row[0] for label, row in rows.items()} != PINS:
            raise AssertionError("period disagreement")
    for word in PINS:
        print(word, *check(word, all_rays=True), flush=True)
