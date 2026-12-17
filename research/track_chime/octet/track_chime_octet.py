"""One stationary Rule 30 gate with a live input and seven bypass labels."""

from functools import cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import stock as packet
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_land import _clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import DELAY, panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load

DISTANCE, ARRIVAL, PORT, PERIOD = 1157, 13732, 276, 14562
WIDTH, TICKS = 1106, 830
FACE = 0x2551d3216bdb0158d7857e365ffc0524f27aeed595a6727b97c9fff5d92407d852350c90c40c8c6104e031fea518a091763597fa606110cc48d3fc80fe44db39cf850256bcf0b266670b977afe0e2a0adb62a159e82937c9a2e749e2368f303af0222146d
BLOCKS = ((FACE, 811, 625), (55539, 19, 13)) + ((SPIN, 23, 16),)*12
BYPASS = {6: 5, 9: 11, 4: 14, 12: 10, 10: 15, 13: 0, 2: 8}
OPEN, LOW, HIGH = 5, 13, 3


def logic(triple):
    return triple[0] == "1" and "1" in triple[1:]


@cache
def controls():
    """Build one common face and low-pair history using the 01000 arrival."""
    state, blocks = 2, []
    for z, width, ticks in BLOCKS:
        state, trace = _clock(z | (state << width), ticks)
        blocks.append((word(z, width), trace))
    face = ""
    for patch, trace in reversed(blocks):
        face = preload(face, len(trace), trace, "python") + patch
    if len(face) != WIDTH or not face.endswith("00"):
        raise AssertionError("geometry")
    _, trace = _clock(int(face[::-1], 2) | (2 << WIDTH), TICKS)
    return face, trace


def certificates():
    """Regenerate all 15 Lean paths. The eastern suffix can be arbitrary."""
    face, edges = controls()
    patch = int(face[::-1], 2)
    cases = [(i, 0, j) for i, j in BYPASS.items()]
    for v in range(2, 32, 4):
        cases.append((OPEN, v, HIGH if logic(word(v, 5)[2:]) else LOW))
    for i, v, j in cases:
        d = DELAY[i]
        wait = 9*d
        z, trace = _clock(patch | (packet(93, 2*wait) << WIDTH), wait)
        if trace != edges[:wait]:
            raise AssertionError(("before contact", i))
        head = (packet(93+11*wait, 2*d+2) ^ (1 << (2*d))) if d else v
        z = z % (1 << WIDTH) | (head << WIDTH)
        width = WIDTH + (2*d+2 if d else 5)
        out, n, path = _certificate(z, width, edges[wait:])
        if n < WIDTHS[j] or out % (1 << WIDTHS[j]) != PHASES[j]:
            raise AssertionError(("landing", i, v, j, n, out))
        yield i, v, j, path


@cache
def issue(target="", backend="auto"):
    face, trace = controls()
    y = preload(target, TICKS, trace, backend)+face
    dist, date = 1736+9*DISTANCE, 1500+10*DISTANCE
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y[:-2], date, rim, backend)
    data = load(west+panel(DISTANCE), backend)
    if len(data) != len(target)+PERIOD:
        raise AssertionError("turn geometry")
    return data


def replay(i=OPEN, east="", right="0", target="1101101001", backend="auto"):
    west = issue(target, backend)
    row = Row(west+word(PHASES[i], WIDTHS[i])+east, -len(west), right=right)
    points = [(ARRIVAL, PORT, 5), (PERIOD, -len(target), len(target)+max(WIDTHS))]
    engine, (contact, out) = sample(row, points, backend)
    if i == OPEN:
        if not contact.startswith("01"):
            raise AssertionError(("header", i, contact))
        j = HIGH if logic(contact[2:]) else LOW
    else:
        j = BYPASS[i]
    if not out.startswith(target+word(PHASES[j], WIDTHS[j])):
        raise AssertionError(("turn", i, contact, j, out))
    return engine, contact, j


if __name__ == "__main__":
    print("verified paths", len(list(certificates())))
    for i in (*BYPASS, OPEN):
        for east in ("", "001", "1101", "01100"):
            name, contact, j = replay(i, east)
            print(f"{name} {i:2} {east or '-':5} {contact} -> {j:2}")
