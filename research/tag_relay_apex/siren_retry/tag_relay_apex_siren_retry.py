"""Repeated Siren messages, physical one-site faults and unclocked detection."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import stock, step
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import cone
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import SHORT, START, detect
from research.tag_relay_apex.overview.tag_relay_apex_lane import PATCH
from research.tag_relay_apex.launch.tag_relay_apex_launch import pulse
from research.tag_relay_apex.siren.tag_relay_apex_siren import (DROP, HEAD_SITES, INITIAL, MESSAGE, MESSAGES,
                                 PACKET, PERIOD, SENSOR, board, source_step, tape)
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance


def certificate():
    """Reconstruct the two suffix paths and the 96 damaged sensor samples."""
    z = (stock(95-3064+11*90, 3000) | int(PATCH[::-1], 2) << 3000
         | int(pulse(5)[::-1], 2) << 3064)
    mask, width, before = (1 << 64)-1, 3464, 0
    for t in range(1404):
        keep, mask = advance(mask, z >> (width-2) & 3)
        width += keep-2
        before |= (keep + 8*mask) << (67*t)
        z = step(z)
    raw = z & ((1 << width)-1)
    if width != 1469 or raw >> 1428 & 15 != 6:
        raise AssertionError("missing four-cell 0110")
    z = raw & ~(1 << 1429)
    mask, during, report = (1 << 64)-1, 0, 0
    for t in range(96):
        if width <= 1421-t:
            raise AssertionError("sensor left the certified interval")
        report |= (z >> (1421-t) & 1) << t
        keep, mask = advance(mask, z >> (width-2) & 3)
        width += keep-2
        during |= (keep + 8*mask) << (67*t)
        z = step(z)
    carrier = stock(95-3064+11*1590, 1330) ^ (1 << 1328)
    if width < 1330 or z & ((1 << 1330)-1) != carrier:
        raise AssertionError("carrier did not recover")
    return dict(raw=raw, before=before, during=during, report=report)


@dataclass(frozen=True)
class Trial:
    labels: tuple
    emitted: tuple
    received: tuple
    high: tuple
    hits: tuple
    remaining: str
    column: str


def replay(seed="1", steps=6, faults=(), *, right="0", backend="auto"):
    """Clear every requested site, even on unmarked visits. Never toggle.

    Run one light cone, sample the station at every tick, then compare
    its two detectors and the physical return messages to the source.
    """
    faults = frozenset(faults)
    if seed not in INITIAL or steps < 1 or any(k not in range(steps) for k in faults):
        raise ValueError("expected a supported seed and faults within the replay")
    future = "10110"
    row = board(INITIAL[seed], steps+1, future, right=right, backend=backend)
    end = steps*PERIOD + SHORT[-1]
    z = int(cone(row, row.start, end+205)[::-1], 2)
    column = bytearray(end)
    launches, messages, emitted, received = [], [], [], []
    for t in range(end):
        k, r = divmod(t, PERIOD)
        origin = -row.start-t
        if r == 0:
            launches.append(z >> origin & ((1 << max(WIDTHS))-1))
            if k == steps:
                west = tape(1, future, backend)
                if origin != len(west) or z & ((1 << origin)-1) != int(west[::-1], 2):
                    raise AssertionError("future command changed")
        if r == PACKET[0] and k < steps:
            emitted.append(word(z >> (origin+PACKET[1]) & 15, 4))
            if k in faults:
                z &= ~(1 << (origin+DROP[1]))
            received.append(word(z >> (origin+PACKET[1]) & 15, 4))
        if r == MESSAGE[0]:
            messages.append(z >> (origin+MESSAGE[1]) & ((1 << 38)-1))
        column[t] = 48 + (z >> (origin+SENSOR[1]) & 1)
        # The packed origin moves right at unit speed.
        z ^= (z >> 1) | (z >> 2)

    column = column.decode("ascii")
    hits = detect(column, wide=False)
    if detect(column, wide=False, dense=True) != hits:
        raise AssertionError("sparse and dense detector disagree")
    bits = "".join(b+"000" for b in seed)
    labels, high, wanted = [], [], []
    next_label = INITIAL[seed]
    for k, msg in enumerate(messages):
        i = MESSAGES.index(msg)
        if i != next_label or launches[k] & ((1 << WIDTHS[i])-1) != PHASES[i]:
            raise AssertionError(("launch or recovered message", k, i))
        labels.append(i)
        q = word(msg, 38)
        head = "" if q[7] == q[18] == "1" else "".join(q[j-MESSAGE[1]] for j in HEAD_SITES)
        write = ("01100110" if q[9] == "1" else
                 "10000000" if (q[7], q[16], q[18]) == ("1", "0", "0") else
                 "0110" if q[15] == "1" else "")
        updated, appended = source_step(bits, k)
        if head != bits[:4] or write != appended or updated != bits[4:]+write:
            raise AssertionError(("head or appendant", k, i, bits, head, write))
        sent = head == "0110"
        if emitted[k] != ("0110" if sent else "0000"):
            raise AssertionError(("incorrect emission", k))
        if received[k] != ("0010" if sent and k in faults else emitted[k]):
            raise AssertionError(("incorrect damaged packet", k))
        high.append(int(column[k*PERIOD+SENSOR[0]]))
        if high[-1] != (sent and k not in faults):
            raise AssertionError(("incorrect receiver", k))
        if sent and k not in faults:
            wanted.append(k*PERIOD+START)
        next_label = {13: 15, 15: 12, 12: 5, 5: 5, 3: 6, 6: 3, 4: 8, 8: 8}[i]
        bits = updated
    if launches[-1] & ((1 << WIDTHS[next_label])-1) != PHASES[next_label]:
        raise AssertionError("incorrect final return")
    if hits != tuple(wanted):
        raise AssertionError(("unexpected detector starts", hits, wanted))
    return Trial(tuple(labels), tuple(emitted), tuple(received), tuple(high), hits, bits, column)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", choices=INITIAL, nargs="?", default="1")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--faults", nargs="*", type=int, default=[])
    args = parser.parse_args()
    certificate()
    result = replay(args.seed, args.steps, args.faults)
    print("visit  phase  emitted  received  sensor")
    for k, i in enumerate(result.labels):
        print(f"{k:5} {i:6}  {result.emitted[k]:7}  {result.received[k]:8}  {result.high[k]}")
    print("All detector starts", result.hits)
    print("Remaining compiled source", result.remaining or "-")
