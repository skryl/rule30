"""All-inverse gate compiler and physical checks with shorter delays.

No source tape, source clock or forward orbit enters compile_row.
The finite replay omits the much longer Binary clock schedule.
"""
from itertools import product

from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import first, sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row, binary


DRIVE = (0, 3, 0, 3, 0, 2, 1, 3, 0)


def backward(target, drive):
    """Rewind the strip under a fixed pair of moving boundary cells.

    Time within a column runs from the latest bit to the earliest.
    Each prior value is an inclusive prefix XOR of the final value
    and the later columns' OR. No search over data or gate states.
    """
    a = c = 0
    for pair in drive:
        a, c = 2*(a+(pair & 1)), 2*(c+(pair >> 1))
    t = len(drive)
    mask = (2 << t)-1
    result = bytearray(len(target))
    for k in range(len(target)-1, -1, -1):
        column = ((a | c) & ~1) | int(target[k])
        power = 1
        while power <= t:
            column = (column ^ (column << power)) & mask
            power *= 2
        a, c = column, a
        result[k] = 48+(column >> t)
    return result.decode("ascii")


def compile_row(label, launch=None):
    """Use the exact inverse operations, with a shorter flight and return."""
    label = binary(label) or "0"
    n = len(label)-1
    if launch is None:
        launch = 7*n+11
    if launch < 0:
        raise ValueError("negative launch delay")
    flight, gates = n+7, 9*n+10
    date = launch+gates+flight
    links = date+1
    origin = 41*links+31
    offset = origin-date+2*flight
    floor = -41*(13-(PHASE+links-date) % 13)
    west_len = origin-date-floor-1+533
    target = (wall(PHASE)*((west_len+532)//533))[:west_len-30][::-1]
    target += f"{STOCK:030b}"[::-1]
    corridor = backward(target, (0,)*flight)+"0"*(2*flight)
    board = backward(corridor, (3,))
    for pin in reversed(label[1:]+"0"):
        board = backward(board, DRIVE)+f"{24652+128*int(pin):016b}"[::-1]
    board += str(1-int(label[0]))
    packet = backward(board, (1,)*launch)+"1"
    if packet[:533] != wall(0)[::-1]:
        raise AssertionError("wrong western exterior")
    row = Row(packet[533:], floor+1, wall(0), "0")
    head = offset+16*(n+1)+launch
    sites = [(launch, head)]
    for k in range(n):
        i = head-7*k-7
        sites.extend(((launch+9*k+2, i), (launch+9*k+9, i)))
    return row, sites, date, origin, date+72+129*links


def toggle(word, k):
    return word[:k]+str(1-int(word[k]))+word[k+1:]


def survey(n, backend="auto"):
    """For each label and each of its single-bit neighbors, compare all
    possible differences at the exposed write on unedited trajectories.
    """
    if n < 0:
        raise ValueError("negative suffix width")
    shots, outcomes = {}, {}
    for digits in product("01", repeat=n+1):
        label = "".join(digits)
        row, sites, date, origin, due = compile_row(label)
        launch, j = sites[0]
        if row[j-launch] != (1-int(digits[0])) ^ (launch % 2):
            raise AssertionError("wrong initial selector")
        queries = []
        for t, _ in sites:
            queries.append((t, row.start-t, len(row.data)+2*t))
        queries.append((date, origin-30, 31))
        mode, readings = sample(row, queries, backend)
        flag = label.count("1") % 2
        if int(readings[-1][::-1], 2) != STOCK+(flag << 30):
            raise AssertionError("wrong sender stock")
        _, hit = first(row, "01", due+15, backend)
        if hit != (None if flag else due):
            raise AssertionError("wrong first report")
        shots[label] = [readings[0]]+readings[1:-1:2]
        outcomes[label] = hit
    for key, rows in shots.items():
        for k, values in enumerate(rows):
            t, site = sites[0 if k == 0 else 2*k-1]
            i = site+t-row.start
            if toggle(values, i) != shots[toggle(key, k)][k]:
                raise AssertionError(("extra differing cell", key, k))
    return mode, outcomes


if __name__ == "__main__":
    for suffix in range(4):
        print(suffix, *survey(suffix))
