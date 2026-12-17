"""Three consecutive generated cyclic-tag tapes at a stationary receiver."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM, _early, _later, _pair, encode, when
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

PORTS = ((63, 50), (125, 26), (145, 19))


def _triple(edits):
    if len(binary(edits)) != 3:
        raise ValueError("expected three edit flags")
    return tuple(map(int, edits))


def reference(bits, switches="000", steps=20):
    """Run the cyclic tag system with any selected tape edits before deletion."""
    _pair(bits)
    edits = _triple(switches)
    tape = bits + "1"
    for k in range(steps + 1):
        if k in (8, 9) and edits[k-8]:
            assert tape in ("01", "1")
            tape = "01" if tape == "1" else "1"
        if k == 10 and edits[2]:
            assert len(tape) == 1
            tape = str(1-int(tape))
        yield tape
        if not tape:
            return
        tape = tape[1:] + (PROGRAM.rules[k % 3] if tape[0] == "1" else "")


@dataclass(frozen=True)
class Trace:
    runner: str
    commands: tuple[tuple[int, str], ...]
    before: tuple[int, int, int]
    after: tuple[int, int, int]
    contact: int | None
    alarm: int | None


def replay(bits, distance=1, switches="000", steps=20, backend="auto"):
    """Replay a single installation. Only the listed diagnostic bits can change."""
    if distance < 1 or steps < 11:
        raise ValueError("use a positive distance and at least eleven commands")
    edits = _triple(switches)
    field = encode(bits, distance)
    d, lead = 533*distance, 1677*distance
    flips = [(lead+t, j) for (t, j), flip in zip(PORTS, edits) if flip]
    boot = [(k, d+50, 10) for k in range(8)]
    fronts = [(lead+63, 47, 4), (lead+125, 24, 3), (lead+145, 19, 1)]
    horizon = max(lead+520, when(steps, distance))
    monitor = [(t, -7, 24) for t in range(horizon+1)]
    windows = sorted(boot + fronts + monitor)
    runner, views = sample(field, windows, backend, flips=flips)
    data = dict(zip(windows, views))

    # Same-tick observations precede the flip. For the edited queue
    # replace only that cell, keeping every other symbol as sampled.
    before = tuple(int(data[q][-1]) for q in fronts)
    after = tuple(bit ^ flip for bit, flip in zip(before, edits))
    assert before == (int(bits == "11"), 1-after[0], 1-after[1])
    first, second, _ = (data[q] for q in fronts)
    commands = [(k, _early(k, data[q])) for k, q in enumerate(boot)]
    commands += [(lead+63, (first[2] if after[0] else "") + first[0]),
                 (lead+125, (second[1] if after[1] else "") + second[0]),
                 (lead+145, str(1-after[2]))]
    for k in range(11, steps+1):
        t = when(k, distance)
        tape = _later(k, data[monitor[t]][:9])
        commands.append((t, tape))
        if not tape:
            break
    assert [w for _, w in commands] == list(reference(bits, switches, steps))

    column = "".join(data[q][4] for q in monitor)
    i = column.find("1001")
    alarm = None if i < 0 else i+3
    contact = next((t for t, q in enumerate(monitor) if data[q][7:9] == "01"), None)
    assert int(data[monitor[lead+228]][5]) == 1-after[2]
    if commands[-1][1]:
        assert alarm is None and contact is None
        if any(edits) or bits == "11":
            # Fixed 11-bit closing band on every nonempty intervention path.
            delay = (85, 85, 267, 176, 163, 176, 202, 85)
            branch = 4*int(bits == "11") + 2*edits[0] + edits[1]
            lock = lead+145+delay[branch]
            assert int(data[monitor[lock]][8:19][::-1], 2) == 0x1A7
    else:
        assert alarm == lead+229 and contact == lead+221
        assert int(data[monitor[contact]][8:][::-1], 2) == 0xADB
    return Trace(runner, tuple(commands), before, after, contact, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="two symbols before the final 1")
    parser.add_argument("--switches", default="000", help="flips at commands 8, 9 and 10")
    parser.add_argument("--distance", type=int, default=1)
    parser.add_argument("--steps", type=int, default=20)
    parser.add_argument("--backend", default="auto")
    result = replay(**vars(parser.parse_args()))
    for index, (date, tape) in enumerate(result.commands):
        print(f"{index:3}  tick {date:6}  {tape or 'ε'}")
    print(f"{result.runner}  before {result.before}  after {result.after}  "
          f"01 at 0 {result.contact}  1001 at −3 ends {result.alarm}")
