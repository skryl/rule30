"""Run the fixed nine-phase Rule 110 feedback loop on Rule 30."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_braid.scan.forward_loom_braid_scan import rule110
from research.forward_loom.treadle.forward_loom_treadle import commands, station
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, SENSOR, SPATIAL, START, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import PERIOD, board, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

ORDER = tuple(map(int, "04400302101300005303410"))
MOVE = (6, 1, 4, 7, 5, 3, 8, 0, 2)
PINS = {"a": 0, "b": 30, "c": 56, "stop": 15}
SEED = (1, 2, 4, 3, 8, 5, 6, 0)
STRIDE = 23*PERIOD


def stream(phase, n):
    bits = ""
    for _ in range(n):
        bits += packet(phase)[7]
        phase = MOVE[phase]
    return bits


def ring(phase, generation):
    """One period of the row, advancing three samples per update."""
    return stream(phase, 8+3*(generation % 8))[-8:]


def reference(phase, rounds, edit=None):
    """Compute the phase reference, including an optional diagnostic."""
    if phase not in range(9) or rounds < 1:
        raise ValueError("expected phase 0 through 8 and positive rounds")
    if edit is not None and (phase != 0 or edit not in PINS or PINS[edit] >= 23*rounds):
        raise ValueError("choose a covered contact in the phase-zero run")
    phases, alarms = [], []
    for k, op in enumerate(ORDER*rounds):
        if k == PINS.get(edit):
            assert phase == 0
            phase = 3
        phases.append(phase)
        phase, marked = station(phase, op)
        if marked:
            alarms.append(k*PERIOD+ANCHOR)
    return tuple(phases+[phase]), tuple(alarms)


@lru_cache(maxsize=1)
def panel(rounds, backend):
    # One additional instruction gives the sensor its complete last period.
    raw = board(ORDER*rounds+(0,), 0, backend=backend)
    return raw.data[: -len(packet(0))]


@dataclass(frozen=True)
class Orbit:
    backend: str
    samples: str
    triple: str
    answer: str
    alarms: tuple
    column: str


def replay(phase=0, rounds=4, edit=None, *, backend="auto"):
    """One exact light cone and a full stationary column, including any edit."""
    phases, alarms = reference(phase, rounds, edit)
    y = panel(rounds, backend)
    z = Row(y+packet(phase)+("01" if phase == 0 else ""), -len(y))
    count = 23*rounds
    points = [(k*PERIOD, 0, 11) for k in range(count+1)]
    points.extend((k*PERIOD+ANCHOR, START, len(SPATIAL)) for k in range(count))
    points.extend((t, SENSOR, 1) for t in range(count*PERIOD))
    points.sort()
    flip = None if edit is None else (PERIOD*PINS[edit], 7)
    actual, data = sample(z, points, backend, flip=flip)
    records = []
    for (t, j, _), s in zip(points, data):
        if j != 0:
            continue
        if flip and t == flip[0]:
            # sample() records this tick before applying the requested flip.
            if int(s[:10][::-1], 2) != 643:
                raise AssertionError((t, s))
            s = s[:7]+"0"+s[8:]
        if not s.startswith(packet(phases[t//PERIOD])):
            raise AssertionError((t, s, phases[t//PERIOD]))
        records.append(s[7])
    column = "".join(s for (_, j, _), s in zip(points, data) if j == SENSOR)
    spatial = tuple(t for (t, j, _), s in zip(points, data) if j == START and s == SPATIAL)
    if alarms != spatial or alarms != tuple(starts(column)):
        raise AssertionError((alarms, spatial, tuple(starts(column))))
    values = "".join(records[::23])
    if edit is None and values != stream(phase, rounds+1):
        raise AssertionError(values)
    triple = "".join(records[k] for k in (0, 30, 56) if k <= count)
    answer = records[92] if count >= 92 else ""
    if answer and edit != "stop" and int(answer) != rule110(*map(int, triple)):
        raise AssertionError((triple, answer))
    return Orbit(actual, values, triple, answer, alarms, column)


def boot(bits):
    """Phase reference for a quiet Treadle prefix. Each bit selects one block."""
    i = 1
    for ch in binary(bits):
        for op in commands(ch):
            i, marked = station(i, op)
            if marked:
                raise AssertionError("startup alert")
    return i


def boot_replay(bits, rounds=1, *, backend="auto"):
    """Load the raw prefix and close the loop on that orbit, with no edits."""
    if rounds < 1:
        raise ValueError("expected positive rounds")
    raw = tuple(op for ch in binary(bits) for op in commands(ch))
    ops = raw+ORDER*rounds
    z = board(ops+(0,), 1, backend=backend)
    count = len(ops)
    points = [(k*PERIOD, 0, 11) for k in range(count+1)]
    points.extend((k*PERIOD+ANCHOR, START, len(SPATIAL)) for k in range(count))
    points.extend((t, SENSOR, 1) for t in range(count*PERIOD))
    points.sort()
    actual, data = sample(z, points, backend)
    phase = 1
    records = []
    for (t, j, _), s in zip(points, data):
        if j != 0:
            continue
        if not s.startswith(packet(phase)):
            raise AssertionError((t, s, phase))
        k = t//PERIOD
        if k >= len(raw) and (k-len(raw)) % 23 == 0:
            records.append(s[7])
        if k < count:
            phase, _ = station(phase, ops[k])
    column = "".join(s for (_, j, _), s in zip(points, data) if j == SENSOR)
    spatial = tuple(t for (t, j, _), s in zip(points, data) if j == START and s == SPATIAL)
    initial = boot(bits)
    expected = tuple(PERIOD*len(raw)+k*STRIDE+197544 for k in range(rounds) if initial == 1)
    if expected != spatial or expected != tuple(starts(column)):
        raise AssertionError((expected, spatial, tuple(starts(column))))
    samples = "".join(records)
    if samples != stream(initial, rounds+1):
        raise AssertionError(samples)
    return Orbit(actual, samples, "", "", expected, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int, choices=range(9), nargs="?")
    parser.add_argument("--boot", help="use a quiet raw Treadle prefix in place of a phase")
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--edit", choices=PINS)
    parser.add_argument("--raw", action="store_true")
    args = parser.parse_args()
    if (args.phase is None) == (args.boot is None) or (args.boot is not None and args.edit):
        parser.error("choose a phase or --boot bits, with edits only in the phase-zero experiment")
    try:
        if args.raw:
            z = (replay(args.phase, args.rounds, args.edit) if args.boot is None
                 else boot_replay(args.boot, args.rounds))
            print(z.backend, len(z.column), "ordinary ticks")
            print("site 7", z.samples, "alarms", z.alarms)
            if z.answer and args.edit != "stop":
                print("inputs", z.triple, "answer", z.answer)
        else:
            phase = args.phase if args.boot is None else boot(args.boot)
            phases, marks = reference(phase, args.rounds, args.edit)
            if args.boot is not None:
                marks = tuple(29*PERIOD*len(args.boot)+t for t in marks)
            print("phase reference", phases[::23], "alarms", marks)
            if args.edit is None:
                for k in range(8):
                    print(k, ring(phase, k))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
