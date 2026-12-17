"""First 00 on site zero followed by the answer at that same site.

The listener consumes one bit per tick. The raw replay also samples each
physical ternary instruction and the traveling ten-site channel.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.solo_fence_reef.double_relay_bobbin_track_solo_fence_reef import (
    ALL, EMIT, SELECT, STATES, _panel, field, mux,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Board:
    row: Row
    commands: tuple
    launch: int
    landing: int
    call: int


def program(maps, pins, east=""):
    mux(pins)
    maps = tuple(maps)
    if any(m not in EMIT for m in maps):
        raise ValueError("each map needs three trits")
    work = tuple(v for m in maps for v in EMIT[m])
    rounds, rem = divmod(len(work) + 3, 5)
    r = 1 + rounds
    cmds = (SELECT,) + work + (SELECT,) * (5 - rem) + (0x006, 0x09F)
    row = _panel(field(cmds) + pins + binary(east), 30 * r + 2)
    return Board(row, cmds, 255 * r + 2, 30 * r, 510 * r + 5)


def listen(samples):
    """Yield the result so far, independently of program length or dates."""
    previous_low = False
    countdown = None
    answer = None
    for value in samples:
        if value not in ("0", "1", 0, 1):
            raise ValueError("expected one raw bit")
        bit = int(value)
        if answer is None:
            if countdown is None:
                if previous_low and not bit:
                    countdown = 10
                previous_low = not bit
            elif countdown:
                countdown -= 1
            else:
                answer = bit
        yield answer


@dataclass(frozen=True)
class Trace:
    packets: tuple
    header: int
    caps: tuple
    column: str
    answer: int


def replay(board, *, backend="auto", extra=0, flip=False):
    if extra < 0:
        raise ValueError("negative extension")
    end = board.landing
    d = board.launch - 3 * len(board.commands)
    # The generated selector is sampled before a diagnostic edit.
    edit = (end - 12, d + 7) if flip else None
    windows = [(t, 0, 1) for t in range(board.call + 13 + extra)]
    windows += [(6 * j, board.launch - 3 * j, 3)
                for j in range(len(board.commands) - 1)]
    windows.append((end, d, 8))
    windows += [(end + 5 + 6 * j, d - 2 - 3 * j, 10)
                for j in range((d - 2) // 3 + 3)]
    windows.sort()
    _, bits = sample(board.row, windows, backend, flip=edit)
    column = "".join(s for (_, _, w), s in zip(windows, bits) if w == 1)
    packets = tuple(s for (_, _, w), s in zip(windows, bits) if w == 3)
    header, = (int(s[::-1], 2) for (_, _, w), s in zip(windows, bits) if w == 8)
    caps = tuple(int(s[::-1], 2) for (_, _, w), s in zip(windows, bits) if w == 10)
    state = 1 if mux(packets[0]) else 2
    for j in range(1, len(packets)):
        if j > 1:
            state = int(ALL[board.commands[j - 1]][state])
        if packets[j] != STATES[state]:
            raise AssertionError(("wrong ternary state", j, packets[j], state))
    expected = int(state == 1) ^ flip
    if header not in ((36, 132) if expected else (68, 196, 228)):
        raise AssertionError(("wrong eight-site terminal", header))
    for k, cap in enumerate(caps):
        if cap & 7 != 4:
            raise AssertionError(("missing 001 front", k, cap))
        if k >= 3:
            valid = (228, 740, 996) if expected ^ (k % 2) else (548, 804)
            if cap not in valid:
                raise AssertionError(("wrong traveling channel", k, cap))
    if column.find("00") != board.call:
        raise AssertionError("unexpected first 00")
    decisions = tuple(listen(column))
    if any(v is not None for v in decisions[:board.call + 12]):
        raise AssertionError("premature listener decision")
    if set(decisions[board.call + 12:]) != {expected}:
        raise AssertionError(("wrong site-zero answer", expected))
    return Trace(packets, header, caps, column, decisions[-1])


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pins")
    parser.add_argument("maps", nargs="*")
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--extra", type=int, default=0)
    args = parser.parse_args()
    board = program(args.maps, args.pins)
    trace = replay(board, flip=args.flip, extra=args.extra)
    print("launch", board.launch, "terminal", board.landing, "first 00", trace.column.find("00"))
    print("pre-edit words", *trace.packets)
    print("header", hex(trace.header), "caps", len(trace.caps))
    print("site zero", trace.column[board.call:board.call + 13], "answer", trace.answer)
