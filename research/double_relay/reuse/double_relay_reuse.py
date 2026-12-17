"""Replay two writes to the same Rule 30 register and transfer its result."""
import argparse
from typing import NamedTuple

from research.double_relay.guard.double_relay_guard import (PACKETS, POSITIVE, RECEIVER, _back, _binary,
                                _bits, _border, _dense, _drive, _evolve, _number,
                                _observe, word)


# Physical offsets measured from each incoming bit and the pass start.
CUTS = {"east": (11, -7), "command": (13, -9), "main": (40, -24)}


def _bit(value):
    if not isinstance(value, int) or value not in (0, 1):
        raise ValueError("expected one bit")
    return int(value)


def shape(d, q, c):
    """Local 70-ray block. Its low bit is the westernmost site."""
    return (word(d) | ((2 + _bit(q)) << 22) | (2228868 << 24)
            | (word(2) << 46) | ((2 + _bit(c)) << 68))


def _read(raw, j):
    return 2*_number(raw, j+4) + _number(raw, j+9)


def _set(raw, j, value):
    return raw & ~(1 << j) | (_bit(value) << j)


def _tail(upper):
    if not isinstance(upper, int) or upper < 0:
        raise ValueError("expected nonnegative packed upper cells")
    return upper


class Trial(NamedTuple):
    first: int
    east: int
    west_signal: int
    east_signal: int
    rewritten: int


def trial(d, q, c, *, stored=None, east_high=None, command=None, upper=0):
    """Optionally replace the main digit, eastern sign and issued command."""
    raw = shape(d, q, c) | (_tail(upper) << 70)
    raw = _evolve(raw, 11)
    first, east = _read(raw, 0), _read(raw, 46)
    if stored is not None:
        word(stored)  # validate two-bit range
        raw = _set(_set(raw, 4, stored//2), 9, stored % 2)
    if east_high is not None:
        raw = _set(raw, 50, east_high)
    raw = _evolve(raw, 2)
    if not _number(raw, 1) or not _number(raw, 47):
        raise AssertionError("missing guard")
    w, e = raw & 1, raw >> 46 & 1
    if command is not None:
        raw = _set(raw, 46, command)
    return Trial(first, east, w, e, _read(_evolve(raw, 27), 0))


def _load(d, q, target, ticks, backend):
    x = shape(d, q, 0)
    return (_back(target, ticks, _border(x, ticks), backend)
            + _bits(x & ((1 << 68)-1), 68))


def parallel(d, q, c, amount, width, *, upper=0, backend="auto"):
    """Feed the first sign to a westward bank during the second debit."""
    if (not isinstance(amount, int) or amount < 0 or not isinstance(width, int)
            or width < amount.bit_length()):
        raise ValueError("amount does not fit the bank")
    tape = _binary(amount, width, "", backend)
    data = _load(d, q, tape, 13, backend)
    j = len(tape)
    raw = int(data[::-1], 2) | ((2+_bit(c)+4*_tail(upper)) << len(data))
    raw = _evolve(raw, 13)
    rewritten = _read(_evolve(raw, 27), j)
    _, enabled, opening, closing, borrow = _observe(raw, j, width)
    if opening != amount:
        raise AssertionError("incorrect bank opening")
    return rewritten, enabled, closing, borrow


def profile(widths, backend="auto"):
    """Finite suffix of the tape for a width schedule. No control input is needed."""
    data = ""
    for k in reversed(tuple(widths)):
        if not isinstance(k, int) or k < 0:
            raise ValueError("expected nonnegative widths")
        data = _drive(POSITIVE, data, backend)
        data = _dense(RECEIVER, data, backend)
        data = _load(3, 1, _binary(0, k, data, backend), 42, backend)
    return data


class Pass(NamedTuple):
    tick: int
    site: int
    command: int
    eastern: int
    first: int
    emitted: int
    rewritten: int
    enabled: int
    bank: int
    packet: int
    next_bit: int


def repeat(widths, command, *, edit=None, upper=0, backend="auto"):
    """Run one cone with optional edit=(pass index, east/command/main)."""
    widths = tuple(widths)
    if edit is not None and (not isinstance(edit, tuple) or len(edit) != 2 or
                             not isinstance(edit[0], int) or edit[0] not in range(len(widths))
                             or edit[1] not in CUTS):
        raise ValueError("invalid edit")
    data = profile(widths, backend)
    j, t = len(data), 0
    raw = int(data[::-1] or "0", 2) | ((2+_bit(command)+4*_tail(upper)) << j)
    out = []
    for i, k in enumerate(widths):
        tick, site = t, t+j-len(data)
        c = _number(raw, j)
        j -= 68
        if _number(raw, j, 70) != shape(3, 1, c):
            raise AssertionError(("invalid initial pair", i))
        raw = _evolve(raw, 11)
        first, east = _read(raw, j), _read(raw, j+46)
        if first != 2 or east != 2-c:
            raise AssertionError(("wrong first write", i))
        if edit == (i, "east"):
            raw ^= 1 << (j+50)
        high = _number(raw, j+50)
        raw = _evolve(raw, 2)
        if _number(raw, j, 2) != 3 or _number(raw, j+46, 2) != 2+high:
            raise AssertionError(("missing guarded command", i))
        if edit == (i, "command"):
            raw ^= 1 << (j+46)
        signal = _number(raw, j+46)
        raw = _evolve(raw, 27)
        rewritten = _read(raw, j)
        if rewritten != first-signal:
            raise AssertionError(("wrong second write", i))
        if edit == (i, "main"):
            raw ^= 1 << (j+4)
        high = _number(raw, j+4)
        raw = _evolve(raw, 2)
        raw, enabled, opening, closing, borrow = _observe(raw, j, k)
        if opening or enabled == high or borrow != enabled:
            raise AssertionError(("wrong bank handoff", i))
        j -= 22*k+95
        raw = _evolve(raw, 65)
        packet = PACKETS.index(_number(raw, j, 8))
        j -= 190
        raw = _evolve(raw, 130)
        if packet != 4*enabled or _number(raw, j, 8) != PACKETS[0 if enabled else 2]:
            raise AssertionError(("wrong receiver packet", i))
        raw = _evolve(raw, 2)
        if _number(raw, j, 2) != 2+enabled:
            raise AssertionError(("wrong next command", i))
        out.append(Pass(tick, site, c, east, first, signal, rewritten,
                        enabled, closing, packet, _number(raw, j)))
        t += 239+13*k
    return tuple(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", nargs="+", type=int)
    parser.add_argument("--command", type=int, choices=(0, 1), default=0)
    parser.add_argument("--edit", nargs=2, metavar=("PASS", "CUT"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        change = (int(args.edit[0]), args.edit[1]) if args.edit else None
        for item in repeat(args.widths, args.command, edit=change, backend=args.backend):
            print(item)
    except ValueError as exc:
        parser.error(str(exc))
