"""Resend a real 0110 after its first high cell or both high cells are cleared.

A nick clears the first one. A blank clears both. The sender sees
neither the selected fault schedule nor the station's report.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_land import LAND, TICKS as LAND_TICKS, _clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import detect, test
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, distance, period
from research.tag_relay_apex.siren.tag_relay_apex_siren import PACKET, SENSOR, source_step
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance

SPINS = 5
PERIOD = period(SPINS)
INITIAL = {"1": 14, "10": 11, "0": 8, "": 9}
MESSAGE = (3522+10*distance(SPINS), distance(SPINS)-1182)
KEYS = ((5538, 19, 13),) + LAND[1:]


@lru_cache(maxsize=1)
def controls():
    """Generate the one landing and its complete return table."""
    state, pieces = MESSAGES[0], []
    for q, width, ticks in KEYS:
        state, trace = _clock((state << width) | q, ticks)
        pieces.append((word(q, width), trace))
    face = ""
    for patch, trace in reversed(pieces):
        face = preload(face, len(trace), trace, "python") + patch
    raw = int(face[::-1], 2)
    image, paths, edges = [], [], None
    for msg in MESSAGES:
        z = raw | msg << len(face)
        width, mask, path = len(face)+38, (1 << 64)-1, 0
        trace = []
        for t in range(LAND_TICKS):
            trace.append(z & 3)
            keep, mask = advance(mask, z >> (width-2) & 3)
            width += keep-2
            path |= (keep + 8*mask) << (67*t)
            z ^= (z >> 1) | (z >> 2)
        if edges is None:
            edges = tuple(trace)
        if tuple(trace) != edges:
            raise AssertionError("input-dependent command edges")
        landed = [i for i in range(16) if width >= WIDTHS[i]
                  and z & ((1 << WIDTHS[i])-1) == PHASES[i]]
        if len(landed) != 1:
            raise AssertionError("unrecognized landing")
        image.append((landed[0]+SPINS) % 16)
        paths.append(path)
    return face, edges, tuple(image), tuple(paths)


def issue(future="", backend="auto"):
    """One complete 17122-site command, including its five final spins."""
    n = distance(SPINS)
    west = future
    for _ in range(SPINS):
        west = preload(west, 16, SPIN_CLOCK, backend) + word(SPIN, 23)
    face, edges, _, _ = controls()
    west = preload(west, LAND_TICKS, edges, backend) + face
    west = preload(west, TICKS, clock(), backend) + word(FACE, WIDTH)[:-2]
    x = 75-(1736+9*n)-2
    rim = tuple(stock(x+11*t) + 2*stock(x+11*t+1) for t in range(101))
    result = load(preload(west, 1500+10*n, rim, backend) + panel(n), backend)
    if len(result) != len(future)+PERIOD:
        raise AssertionError("wrong command width")
    return result


@lru_cache(maxsize=12)
def tape(steps, future="", backend="auto"):
    if steps < 0:
        raise ValueError("negative visit count")
    for _ in range(steps):
        future = issue(future, backend)
    return future


def board(i, steps, future="", *, right="0", backend="auto"):
    if i not in range(16):
        raise ValueError("invalid register")
    lower = tape(steps, future, backend)
    return Row(lower + word(PHASES[i], WIDTHS[i]), -len(lower), right=right)


@dataclass(frozen=True)
class Trial:
    labels: tuple
    emitted: tuple
    received: tuple
    arriving: tuple
    hits: tuple
    remaining: str
    column: str


def decode(q):
    """Read the source and a total loss from the physical message."""
    flag = q[5] == q[3] == "1"
    head = (q[14] + ("110" if flag else "000")) if q[30] == "1" else ""
    write = ("10000000" if q[37] == "1" else "0110" if q[14] == "1" else
             "01100110" if flag else "")
    return head, write, q[13] == q[2] == "1"


def replay(seed="1", steps=6, *, nick=(), blank=(), right="0", backend="auto"):
    """One packed orbit, including a fresh command to finish all detectors."""
    nick, blank = frozenset(nick), frozenset(blank)
    if seed not in INITIAL or steps < 1 or nick & blank or any(
            k not in range(steps) for k in nick | blank):
        raise ValueError("expected an allowed seed and disjoint, in-range visit sets")
    future = "011010"
    row = board(INITIAL[seed], steps+1, future, right=right, backend=backend)
    end = steps*PERIOD+3193
    z = int(cone(row, row.start, end+182)[::-1], 2)
    column = bytearray(end)
    boundary, sent, received, messages = [], [], [], []
    for t in range(end):
        n, s = divmod(t, PERIOD)
        origin = -row.start-t
        if s == 0:
            boundary.append(z >> origin & ((1 << max(WIDTHS))-1))
            if n == steps:
                west = tape(1, future, backend)
                if origin != len(west) or z & ((1 << origin)-1) != int(west[::-1], 2):
                    raise AssertionError("western continuation changed")
        if s == PACKET[0] and n < steps:
            j = origin+PACKET[1]
            sent.append(word(z >> j & 15, 4))
            if n in nick:
                z &= ~(2 << j)
            if n in blank:
                z &= ~(6 << j)
            received.append(word(z >> j & 15, 4))
        if s == MESSAGE[0]:
            messages.append(z >> (origin+MESSAGE[1]) & ((1 << 38)-1))
        column[t] = 48 + (z >> (origin+SENSOR[1]) & 1)
        z ^= (z >> 1) | (z >> 2)

    # The source, visit labels and loss types are checked after the run.
    column = column.decode("ascii")
    bits = "".join(b+"000" for b in seed)
    table = controls()[2]
    i = INITIAL[seed]
    labels, arriving, healthy, damaged, wanted = [], [], [], [], []
    for n, msg in enumerate(messages):
        if boundary[n] & ((1 << WIDTHS[i])-1) != PHASES[i]:
            raise AssertionError(("wrong controller state", n, i))
        labels.append(i)
        flag = bits.startswith("0110")
        expected = "0110" if flag else "0000"
        observed = ("0000" if n in blank else "0010" if flag and n in nick else expected)
        if (sent[n], received[n]) != (expected, observed):
            raise AssertionError(("wrong flag cells", n))
        actual = MESSAGES.index(msg)
        arriving.append(actual)
        if actual != (6 if flag and n in blank else i):
            raise AssertionError(("wrong return message", n, actual, i))
        head, write, erased = decode(word(msg, 38))
        updated, grows = source_step(bits, n)
        if head != bits[:4] or write != grows or erased != (flag and n in blank):
            raise AssertionError(("wrong message taps", n, bits, head, write, erased))
        if flag and n not in blank:
            wanted.append(PERIOD*n+2104)
            if n in nick:
                damaged.append(PERIOD*n+2104)
            else:
                healthy.append(PERIOD*n+2109)
        i, bits = table[actual], updated
    if boundary[-1] & ((1 << WIDTHS[i])-1) != PHASES[i]:
        raise AssertionError("wrong final landing")
    for dense in (False, True):
        hits = detect(column, 8, dense=dense)
        if (test(column, 8, False, dense=dense), test(column, 8, True, dense=dense), hits) != (
                tuple(healthy), tuple(damaged), tuple(wanted)):
            raise AssertionError(("unexpected report", dense, hits, wanted))
    return Trial(tuple(labels), tuple(sent), tuple(received), tuple(arriving), hits, bits, column)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", choices=INITIAL, nargs="?", default="1")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--blank", nargs="*", type=int, default=[])
    parser.add_argument("--nick", nargs="*", type=int, default=[])
    args = parser.parse_args()
    a = replay(args.seed, args.steps, blank=args.blank, nick=args.nick)
    print("visit  phase  emitted  received  message")
    for k, i in enumerate(a.labels):
        print(f"{k:5} {i:6}  {a.emitted[k]:7}  {a.received[k]:8}  {a.arriving[k]}")
    print("All detector starts", a.hits)
    print("Remaining compiled source", a.remaining or "-")
