"""Rule 30 active sender, two misses followed by a generated decision."""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import WEST_TAIL, bits, strip
from research.general.rule30.rule30 import Row, binary
from research.track.singleton.track_singleton import rotation, visits
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, walk
from research.watch_head_canal.solo_armed.watch_head_canal_solo_armed import B, LOCKED, NAMES


def program(idle, a, b, v):
    if any(x not in (0, 1) for x in (idle, a, b, v)):
        raise ValueError("expected four binary inputs")
    base = 0x1d66680ea9c7f2a if idle else 0x18e6680ea9c7f2a
    return base | (a << 34) | (b << 44) | (v << 58)


def install(source, tick, distance=0):
    """Prepare the active receiver to the west of the original moving ray."""
    j = geometry(tick, distance)[0]-21
    old = source
    near = far = 0
    for r in range(tick):
        near |= (old & 1) << r
        far |= ((old >> 1) & 1) << r
        old ^= (old >> 1) | (old >> 2)
    terminal = strip(-41*tick, 41*tick) + bits(program(1, 0, 0, 0), 58)
    initial = bytearray(len(terminal))
    mask = (1 << tick)-1
    for i in reversed(range(len(terminal))):
        value = near | far
        d = 1
        while d < tick:
            value ^= value >> d
            d *= 2
        if terminal[i] == "1":
            value ^= mask
        near, far = value, near
        initial[i] = 48 + (near & 1)
    west = strip(0, j-42*tick)
    return Row(west + initial.decode() + bits(source, max(1, source.bit_length())), 0, WEST_TAIL), j


def observe(row, tick, j, backend, flip):
    end = tick+212+65*((j+24)//19+1)
    queries = [(t, 0, 1) for t in range(end+1)]
    queries.extend((tick+11*k, j+k, 59) for k in range(6))
    edit = (tick+33, j+41) if flip else None
    engine, raw = sample(row, sorted(queries), backend, flip=edit)
    trace = "".join(x for x in raw if len(x) == 1)
    alarm = next((t for t in range(137, len(trace)) if trace[t] != trace[t-137]), None)
    rows = [x for x in raw if len(x) == 59]
    states = []
    for data in rows:
        states.append(NAMES[int(data[:32][::-1], 2)])
        if states[-1] not in "AB":
            break
    return engine, rows, "".join(states), alarm


def replay(idle, a, b, v, j=137, suffix="", backend="auto", flip=False, mounted=None):
    if j < 137 or (flip and (a or b)):
        raise ValueError("put the sender at least 137 sites east and edit only the last decision")
    lo = bits(program(idle, a, b, v), 59)
    if mounted is None:
        row, tick = Row(lo+binary(suffix), j, WEST_TAIL), 0
    else:
        if (idle, a, b) != (1, 0, 0):
            raise ValueError("the selected adapter uses two empty slots and low-active data")
        source, tick = mounted
        row, j = install(source, tick)
    engine, rows, states, alarm = observe(row, tick, j, backend, flip)
    if rows[0] != lo:
        raise AssertionError(("installation", lo, rows[0]))
    slot = bits(B, 34)
    if not a and rows[2][:35] != slot+str(b):
        raise AssertionError(("second check", rows[2]))
    last = (v != idle)
    if not (a or b):
        if rows[2][46:48] != ("01" if last else "10") or int(rows[3][38]) != int(not last):
            raise AssertionError(("generated wire", rows[2], rows[3]))
        if last != flip:
            if rows[4][:35] != slot+"1":
                raise AssertionError(("third check", rows[4]))
        elif rows[4][:32] != bits(LOCKED, 32):
            raise AssertionError(("expected lock", rows[4]))
    if (alarm is not None) != bool(a or b or (last != flip)):
        raise AssertionError(("alarm", states, alarm))
    return engine, states, alarm


def fixture(backend="auto"):
    """Independent small rank-four probe, one receiver per chosen date."""
    seed = 3 << 127
    rank = 4
    site = (walk(seed, 1 << rank) ^ seed).bit_length()-1
    source = seed >> site
    u = 1 << (rank-1)
    turn = rotation(walk(source, 1) & 1, walk(source, 1+u) & 1)
    for head, tail in product(range(2), repeat=2):
        tick = 1+u*(turn+head+tail)
        v = walk(source, tick) & 1
        yield head, tail, tick, v, replay(1, 0, 0, v, backend=backend, mounted=(source, tick))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("make orbit_fast")
    print("Idle, A, B, V, backend, markers, first clock break")
    for args4 in product(range(2), repeat=4):
        print(*args4, *replay(*args4, backend=args.backend))
    print("Track raw commands, calibrated low visits (command, rank)")
    for word in ("00000", "00100"):
        print(word, [(k, r) for k, _, r, v in visits("00100", word, 200) if v == 0])
    print("Independent small mounted probes, head, tail, tick, V, observation")
    for record in fixture(args.backend):
        print(*record)


if __name__ == "__main__":
    main()
