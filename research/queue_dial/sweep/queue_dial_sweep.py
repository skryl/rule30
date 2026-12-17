"""Rank-free inverse Sweep installer. The replay shortens all three delays."""
from itertools import product

from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import first, sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.parity.queue_veto_parity import walk
from research.queue_veto.uniform.queue_veto_uniform import backward, DRIVE
from research.general.rule30.rule30 import Row, binary


def aperture():
    """Verify all four inputs. No eastern data after these can matter."""
    for pair in range(4):
        x = 6 + (pair << 3)
        if (x & 3, walk(x, 1) & 3, walk(x, 2) & 1) != (2, 1, bool(pair)):
            raise AssertionError(pair)
    return 4


def compile_row(label, launch, flight):
    """Use the width and literal labels only, with supplied uniform delays."""
    label = binary(label) or "0"
    if min(launch, flight) < 0:
        raise ValueError("negative delay")
    pick = launch + 9*(len(label)-1) + 10
    contact = pick + flight + 2
    links = contact + 1
    origin = 41*links + 31
    offset = origin-contact + 2*flight + 3
    bottom = -328
    size = origin-contact-bottom-1+533
    target = (wall(PHASE)*((size+532)//533))[:size-30][::-1]
    target += f"{STOCK:030b}"[::-1]
    gate = backward(target, (2, 1))+"011"
    strip = backward(gate, (0,)*flight)+"0"*(2*flight)
    board = backward(strip, (3,))
    for digit in reversed(label[1:]+"0"):
        board = backward(board, DRIVE)+f"{24652+128*int(digit):016b}"[::-1]
    board += str(1-int(label[0]))
    packet = backward(board, (1,)*launch)+"1"
    if packet[:533] != wall(0)[::-1]:
        raise AssertionError("wrong western exterior")
    row = Row(packet[533:], bottom+1, wall(0), "0")
    return row, offset, pick, contact, origin, contact+72+129*links


def replay(label, launch=2, flight=31, backend="auto", probes=()):
    row, offset, pick, contact, origin, due = compile_row(label, launch, flight)
    flag = label.count("1") % 2
    windows = [(pick+u, offset+pick-u, 2) for u in range(flight+1)]
    windows.append((contact, origin-30, 31))
    mode, values = sample(row, windows, backend)
    if any(bool(int(pair)) != flag for pair in values[:-1]):
        raise AssertionError("bad motion")
    if int(values[-1][::-1], 2) != STOCK+(flag << 30):
        raise AssertionError("wrong contact")
    _, alarm = first(row, "01", due+8, backend)
    if alarm != (None if flag else due):
        raise AssertionError("wrong alarm")
    if flag and probes:
        raise ValueError("single veto applies to even inputs")
    for rank in probes:
        u = (1-rank)//2
        if not 0 <= u <= flight:
            raise ValueError("probe outside flight")
        edit = (pick+u, offset+pick+u+rank)
        _, (panel,) = sample(row, windows[-1:], backend, flip=edit)
        _, report = first(row, "01", due+8, backend, flip=edit)
        if int(panel[::-1], 2) != STOCK+(1 << 30) or report is not None:
            raise AssertionError(("failed veto", edit))
    return mode, alarm, len(probes)


if __name__ == "__main__":
    aperture()
    for n in (1, 2):
        for bits in product("01", repeat=n):
            label = "".join(bits)
            vetoes = () if label.count("1") % 2 else range(-62, 2)
            print(label, *replay(label, probes=vetoes))
