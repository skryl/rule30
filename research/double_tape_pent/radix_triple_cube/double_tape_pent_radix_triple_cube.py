"""One-row physical AND and a three-site selector for the next tag append."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape_pent.radix_triple.double_tape_pent_radix_triple import KEY, PINS, TAG, board, contact
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, SENSOR, SPATIAL, START, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SITES = (4289, 4294)
CUBE = (4289, 4292, 4293)
DELAY = PERIOD - PINS[0][0]
PREPARE = TAG + TAG[:1]


@dataclass(frozen=True)
class Result:
    backend: str
    commands: str
    writes: str
    packets: tuple
    starts: tuple | None


@lru_cache(maxsize=2)
def quiet(backend):
    return contact(4, 0, backend)[0]


def install(inputs, backend="auto"):
    """Two bits edit only the quiet contact. Three use a prepared right packet."""
    if len(inputs) not in (2, 3) or set(inputs) - {"0", "1"}:
        raise ValueError("supply two or three bits in order H,J or H,J,K")
    row = quiet(backend)
    data = list(row.data)
    sites = SITES if len(inputs) == 2 else CUBE
    if len(inputs) == 3:
        for z in range(4290, row.start + len(data)):
            data[z-row.start] = "1" if z in (4290, 4291, 4294) else "0"
    for z, bit in zip(sites, inputs):
        data[z-row.start] = bit
    return Row("".join(data), row.start)


def replay(inputs, *, backend="auto", scan=False):
    """Read a single unmodified orbit through the next productive return."""
    row = install(inputs, backend)
    _, bodies = board(PREPARE, backend)
    h, j = map(int, inputs[:2])
    k = int(inputs[2]) if len(inputs) == 3 else 1-j
    c = j ^ (1-k) if len(inputs) == 3 else 1-j
    a = h ^ k
    q = a & (1-c)
    words = (f"{a}{c}{q}", f"{c}{q}0", f"{q}00", f"{q}0{q}")
    start = PINS[0][0]
    probes = []
    checks = {}

    def check(t, x, text, role):
        probe = t, x, len(text)
        probes.append(probe)
        checks[probe] = (role, text)

    for turn, digits in enumerate((f"{h}{k}{c}", *words[:-1])):
        offset = turn*PERIOD-start
        for index, (digit, body) in enumerate(zip(digits, bodies[turn])):
            t, z = PINS[index]
            check(offset+t, z-len(body), body+digit, "command")
        for index, digit in zip((4, 6, 8), words[turn]):
            t, z = PINS[index]
            check(offset+t, z, digit, "write")
        edge = offset + PERIOD
        check(edge, 0, packet(int(words[turn], 2) ^ 4), "packet")
        if turn < 3:
            probes.append((edge+ANCHOR, START, len(SPATIAL)))
    end = DELAY+3*PERIOD
    if scan:
        probes.extend((t, SENSOR, 1) for t in range(end))
    probes.sort()
    engine, samples = sample(row, probes, backend)
    column, commands, writes, emitted = [], [], [], []
    for probe, value in zip(probes, samples):
        t, x, _ = probe
        if x == SENSOR:
            column.append(value)
        elif x == START:
            if value == SPATIAL:
                emitted.append(t)
        else:
            role, expected = checks[probe]
            if value != expected:
                raise AssertionError((role, t, x, value[-20:], expected[-20:]))
            if role == "command":
                if int(value[-19:][::-1], 2) != KEY[int(value[-1])]:
                    raise AssertionError(("opcode", t))
                commands.append(value[-1])
            if role == "write":
                writes.append(value)
    starts = tuple(DELAY+turn*PERIOD+ANCHOR for turn in range(3) if words[turn] == "000")
    if tuple(emitted) != starts:
        raise AssertionError(("spatial anchors", emitted, starts))
    if scan and tuple(positions("".join(column), VERTICAL)) != starts:
        raise AssertionError("unexpected vertical detector report")
    return Result(engine, "".join(commands), "".join(writes), words, starts if scan else None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs")
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    try:
        r = replay(args.inputs, scan=args.scan)
    except ValueError as exc:
        parser.error(str(exc))
    print(r.backend, DELAY+3*PERIOD, "ticks")
    print("turn  command bits  writes  station")
    for i, packet_bits in enumerate(r.packets):
        print(f"{i:4d}      {r.commands[3*i:3*i+3]}       {r.writes[3*i:3*i+3]}     {packet_bits}")
    if args.scan:
        print("alarm starts", r.starts)


if __name__ == "__main__":
    main()
