"""A cyclic-tag display with two generated leading bits and a distant one-site alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT


PROGRAM = Program(("0", "1", "01"))


def _pair(bits):
    if len(binary(bits)) != 2:
        raise ValueError("expected two bits")
    return tuple(map(int, bits))


def encode(bits, distance=0):
    """Logical input pq1. Only sites 52 and 54 of period distance carry data."""
    p, q = _pair(bits)
    if distance < 0:
        raise ValueError("negative distance")
    data = list(RIGHT)
    data[51], data[53] = str(1-p), str(q)
    return Row("".join(data), 1+533*distance, LEFT, RIGHT)


def when(k, distance=0):
    if k < 0 or distance < 0:
        raise ValueError("negative command or distance")
    if k < 8:
        return k
    if k < 10:
        return (63, 86)[k-8]
    j, r = divmod(k-8, 3)
    return 216+1677*distance+13*j+(0, 5, 12)[r]


def _slot(on, value):
    return str(value) if on else ""


def _early(k, sites):
    # The arguments are the literal cells 50..59 in increasing order.
    a, b, c, d, e, f, _, h, i, j = map(int, sites)
    return (
        f"{1-c}{e}{d}",
        f"{1-f}{c}"+_slot(d, 1-d),
        str(1-b)+_slot(1-d, d)+_slot(1-f, 1-b),
        _slot(e, c)+f"{d}{1-d}"+_slot(d, d),
        str(1-e)+_slot(1-a, c)+_slot(1-i, b)+_slot(1-d, d),
        str(1-d)+_slot(j, d)+_slot(d, d),
        _slot(d, 1-e)+str(1-f)+_slot(f, f),
        _slot(1-h, d)+_slot(h, 1-c)+_slot(h, c),
    )[k]


def _later(k, sites):
    # Sites -7..1. Never inspect the sender again.
    if (k-8) % 3 == 0:
        return sites[0] if sites[4] == "0" else ""
    if (k-8) % 3 == 1:
        return _slot(sites[8] == "0", sites[7])+sites[6]
    return sites[5]


def reference(bits, switches="00", steps=20):
    """Run the CTS separately, optionally changing the leading 0 at 8 and 9."""
    _pair(bits)
    edits = _pair(switches)
    tape = bits+"1"
    for k in range(steps+1):
        if k in (8, 9) and edits[k-8]:
            assert tape in ("1", "01")
            tape = "1" if tape == "01" else "01"
        yield tape
        if not tape:
            return
        tape = tape[1:]+(PROGRAM.rules[k % 3] if tape[0] == "1" else "")


@dataclass(frozen=True)
class Trace:
    runner: str
    commands: tuple[tuple[int, str], ...]
    probes: tuple[int, int]
    relays: tuple[str, ...]
    contact: int | None
    alarm: int | None


def replay(bits, distance=0, switches="00", steps=20, backend="auto"):
    """Measure an ordinary orbit, or a separate history with live-bit interventions."""
    if steps < 11:
        raise ValueError("observe through command 11 or later")
    x = encode(bits, distance)
    u, v = _pair(switches)
    d, arrival = 533*distance, 221+1677*distance
    flips = [(63, d+50)]*u+[(86, d+44)]*v
    horizon = max(when(steps, distance), arrival+191)
    early = [(k, d+50, 10) for k in range(8)]
    stages = [(63, d+1, 50), (86, d+1, 44)]
    links = [(221+129*k, d-41*k-1, 18) for k in range(13*distance+1)]
    receiver = [(t, -7, 9) for t in range(horizon+1)]
    windows = sorted(early+stages+links+receiver)
    runner, views = sample(x, windows, backend, flips=flips)
    raw = dict(zip(windows, views))
    probes = tuple(int(raw[w][-1]) for w in stages)
    # sample() gives the value before any diagnostic edit on that tick.
    for w, edit in zip(stages, (u, v)):
        t, _, size = w
        seen = raw[w]
        assert seen[:-1] == "".join(str(COLUMNS[-j] >> ((11+t) % 13) & 1)
                                    for j in range(1, size))
        raw[w] = seen[:-1]+str(int(seen[-1]) ^ edit)
    tapes = [_early(k, raw[w]) for k, w in enumerate(early)]
    first, second = (raw[w] for w in stages)
    tapes += [_slot(first[49] == "1", first[48])+first[46],
              _slot(second[43] == "0", second[42])+second[39]]
    for k in range(10, steps+1):
        tapes.append(_later(k, raw[receiver[when(k, distance)]]))
        if not tapes[-1]:
            break
    assert tapes == list(reference(bits, switches, steps))

    relays = tuple(_slot(raw[w][2] == "0", raw[w][1])+raw[w][0] for w in links)
    assert all(tape == tapes[9] for tape in relays)
    bars = [raw[w] for w in receiver]
    contact = next((t for t, row in enumerate(bars) if row[7:] == "01"), None)
    column = "".join(row[4] for row in bars)
    start = column.find("1001")
    alarm = start+3 if start >= 0 else None
    if not tapes[-1]:
        assert all(int(raw[w][2:][::-1], 2) == PACKET for w in links)
        assert contact == arrival and alarm == when(len(tapes)-1, distance)
    else:
        assert alarm is None and contact is None
    commands = tuple((when(k, distance), tape) for k, tape in enumerate(tapes))
    return Trace(runner, commands, probes, relays, contact, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="first two symbols of the initial tape pq1")
    parser.add_argument("--distance", type=int, default=0, help="number of periods east")
    parser.add_argument("--switches", default="00", help="diagnostic flips at 63 and 86")
    parser.add_argument("--steps", type=int, default=20)
    parser.add_argument("--backend", default="auto")
    result = replay(**vars(parser.parse_args()))
    for index, (tick, tape) in enumerate(result.commands):
        print(f"{index:3}  tick {tick:6}  {tape or 'ε'}")
    print(f"{result.runner}  pre-edit bits {result.probes}  "
          f"receipts {len(result.relays)}  01 at 0 {result.contact}  "
          f"1001 at −3 ends {result.alarm}")
