"""Three live one-cell choices and two bypasses on a Rule 30 orbit."""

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

DISTANCE, ARRIVAL, PORT, PERIOD = 1081, 12972, 200, 13570
WIDTH, TICKS = 798, 598
FACE = int("11422579790ad6bd739ed41d2c4198e4e490567a30302c5350e53ac42839312d1d733e48"
           "463f54d8923cf8f5f40c6f35091e9a401edfb4477a6d6fa8e5026ae3582f903c6db2b97", 16)
BLOCKS = ((FACE, 572, 441), (66066, 19, 13)) + ((SPIN, 23, 16),)*9
BYPASS = {4: 5, 8: 11}
OPEN = {5: (12, 10), 6: (13, 6), 9: (14, 8)}


def offset(i):
    return 11*DELAY[i] + 2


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
    """Check complete paths through the receiver and the six landing choices."""
    face, edges = controls()
    patch = int(face[::-1], 2)
    for i in (*OPEN, *BYPASS):
        d = DELAY[i]
        wait = 9*d
        y, trace = _clock(patch | (packet(93, 2*wait) << WIDTH), wait)
        if trace != edges[:wait]:
            raise AssertionError(("before contact", i))
        head = packet(93+11*wait, 2*d+2) ^ (1 << (2*d))
        z = y % (1 << WIDTH) | (head << WIDTH)
        width = WIDTH + 2*d+2
        outputs = OPEN[i] if i in OPEN else (BYPASS[i],)
        if i in OPEN:
            end = offset(i)
            z, n, proof = _certificate(z, width, edges[wait:end])
            if n < WIDTH:
                raise AssertionError(("guard", i, n))
            yield i, None, None, proof
            z %= 1 << WIDTH
            wait, width = end, WIDTH + 1
        for bit, j in enumerate(outputs):
            out, n, path = _certificate(z | (bit << WIDTH), width, edges[wait:])
            if n < WIDTHS[j] or out % (1 << WIDTHS[j]) != PHASES[j]:
                raise AssertionError(("landing", i, bit, j, n, out))
            yield i, bit, j, path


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


def replay(i=5, east="", right="0", target="1101101001", backend="auto"):
    west = issue(target, backend)
    row = Row(west+word(PHASES[i], WIDTHS[i])+east, -len(west), right=right)
    points = [(ARRIVAL+offset(k), PORT+offset(k), 1) for k in OPEN]
    points.append((PERIOD, -len(target), len(target)+max(WIDTHS)))
    engine, samples = sample(row, points, backend)
    bits = "".join(samples[:-1])
    j = OPEN[i][int(bits[tuple(OPEN).index(i)])] if i in OPEN else BYPASS[i]
    if not samples[-1].startswith(target+word(PHASES[j], WIDTHS[j])):
        raise AssertionError(("turn", i, bits, j, samples[-1]))
    return engine, bits, j


LABELS = (5, 6, 9, 4)
SLOT = 1 << 20
MARK = PERIOD + 2109


def tag(i, high):
    """The two east patches differ only at absolute site 40."""
    return "0"*(33-WIDTHS[i]) + word(535 + 128*int(high), 12)


def advance(phase, state, high, stutter=False):
    if state == 3 or not high:
        return state
    if phase == 26:
        return 3 if state == 2 else 1
    return 2 if phase == 23 and (state == 1 or stutter and state == 2) else 0


def landing(phase, stutter=False):
    """A common table for the current clock residue and all pulse choices."""
    inverse = (7, 13, 2, 1, 0, 10, 14, 4, 8, 6, 11, 5, 12, 3, 9, 15)
    result = [inverse[LABELS[3]]] * 16
    for state, i in enumerate(LABELS[:3]):
        for b, j in enumerate(OPEN[i]):
            result[j] = inverse[LABELS[advance(phase, state, b, stutter)]]
    return tuple(result)


def west(phase, future, backend, stutter=False):
    from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, compile as bridge
    from research.track_chime.beat.track_chime_beat import _wait

    lower = future
    for _ in range(4):
        lower = _wait(1240, lower, backend)
    lower = board(bridge(landing(phase, stutter)), 0, lower, backend=backend).data[:-WIDTHS[0]]
    lower = issue(lower, backend)
    if len(lower) != SLOT + len(future):
        raise AssertionError("slot length")
    return lower


def turn(state, high, phase=26, *, full=False, stutter=False, backend="auto"):
    """A single unedited cone. The full test includes the marker and register."""
    from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import PROBES, SITE, pattern
    from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST

    i = LABELS[state]
    target = "1101101001"
    lower = west(phase, target, backend, stutter) if full else issue(target, backend)
    row = Row(lower + word(PHASES[i], WIDTHS[i]) + tag(i, high), -len(lower))
    points = [(ARRIVAL+offset(k), PORT+offset(k), 1) for k in OPEN]
    points += [(PERIOD, 0, max(WIDTHS)), (PERIOD+7, 17, 1), (PERIOD+8, 17, 1)]
    probes = tuple(range(7))+PROBES
    if full:
        points += [(MARK+j, SITE, 1) for j in probes]
        points += [(PERIOD+FULL_COST, 0, max(WIDTHS)), (SLOT, -len(target), len(target)+max(WIDTHS))]
    engine, values = sample(row, points, backend)
    contacts = "".join(values[:3])
    packet, data, enable = values[3:6]
    if state < 3 and int(contacts[state]) != int(high):
        raise AssertionError(("pin", state, high, contacts))
    if int(data) != int(high and state < 3) or int(enable) != int(state < 3):
        raise AssertionError(("line", state, high, data, enable))
    j = OPEN[i][int(data)] if i in OPEN else BYPASS[i]
    if not packet.startswith(word(PHASES[j], WIDTHS[j])):
        raise AssertionError(("landing", state, high, j))
    next_state = advance(phase, state, int(data), stutter)
    if full:
        mark = all(b == pattern()[k] for b, k in zip(values[6:-2], probes))
        landed, final = values[-2:]
        m = landing(phase, stutter)[j]
        n = LABELS[next_state]
        if mark != (state == 3) or not landed.startswith(word(PHASES[m], WIDTHS[m])):
            raise AssertionError(("bridge", state, j, m, mark))
        if not final.startswith(target+word(PHASES[n], WIDTHS[n])):
            raise AssertionError(("return", state, n))
    return engine, contacts, data+enable, j, next_state


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true", help="check complete 1,048,576-tick slots")
    cli.add_argument("--phase", type=int, choices=range(35), default=26)
    cli.add_argument("--stutter", action="store_true", help="retain state 2 through further phase-23 highs")
    cli.add_argument("--state", type=int, choices=range(4))
    args = cli.parse_args()
    print("verified paths", len(list(certificates())))
    for s in range(4) if args.state is None else (args.state,):
        for b in (0, 1):
            key, ports, pair, label, after = turn(s, b, args.phase, full=args.full, stutter=args.stutter)
            result = f" next={after}" if args.full else ""
            print(f"{key} state={s} pin={b} contacts={ports} x17={pair} label={label}{result}")
