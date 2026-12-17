"""All-time 0011 after a stream of actual writes in Rule 30.

The source is a sublanguage of the Bobbin Exact circuit compiler.
The raw Rule 30 installer uses dummy incoming markers for each instruction.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool
from research.general.orbits.orbits import sample
from research.quad.courier.quad_courier import evaluate, instruction, marker, pairs
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.oscillator.watch_head_canal_oscillator import KEY, RHYTHM, cold, pin, release


def ops(bits):
    if len(binary(bits)) % 3:
        raise ValueError("use triples of control bits")
    return [bits[i:i+3] for i in range(0, len(bits), 3)]


def word(x, width):
    return f"{x:0{width}b}"[::-1]


def recover(low, high, ticks):
    """Descending ray inverse. A packed temporal column fits in 34 bits."""
    trace = list(pairs(high, ticks))
    a = sum((pair & 1) << i for i, pair in enumerate(trace))
    b = sum((pair >> 1) << i for i, pair in enumerate(trace))
    mask = (1 << ticks)-1
    out = bytearray(len(low))
    for i in range(len(low)-1, -1, -1):
        c = (a | b) | (int(low[i]) << ticks)
        # Suffix parity recovers all preceding times from the last bit.
        c ^= c >> 1
        c ^= c >> 2
        c ^= c >> 4
        c ^= c >> 8
        c ^= c >> 16
        c ^= c >> 32
        b, a = a, c & mask
        out[i] = 48+(a & 1)
    return out.decode()


def tempo(n):
    return 33*n+35


def start(n):
    t = tempo(n)
    return pin(t)-t+7+48*n


@lru_cache(16)
def entrance(n):
    t = tempo(n)
    target = "".join(str(cold(37+i-31*t)) for i in range(31*t)) + word(KEY, 17)
    # Last eight rays read 19. The top zero belongs to the incoming marker.
    port = recover(target, 19, 4)+word(19, 7)
    return recover(port, marker(0), 31)


def board(q, bits):
    if q not in (0, 1):
        raise ValueError("use one bit for q")
    commands = ops(bits)
    n = len(commands)
    edge = 142+72*tempo(n)
    low = entrance(n)
    for command in reversed(commands):
        data = instruction(command)
        low = recover(low, data | (marker(0) << 48), 33)+word(data, 48)
    if edge+len(low) != start(n):
        raise AssertionError("width")
    left = "".join(str(cold(37+edge-i)) for i in range(143))
    return Row(low+word(marker(q), 46)+"".join(TABLE), edge, left)


def source(q, bits):
    """Run the huge Bobbin tape with shared concatenations of residue strings."""
    pool = Pool()
    slots = [pool.node(0, (q, q))]
    for i, g in enumerate(ops(bits), 1):
        row = (evaluate(g, 0), evaluate(g, 1))
        slots.append(pool.node(i, row*(1 << i)))
    root = pool.join(pool.control(len(slots)), *reversed(slots))
    return pool.execute(root, len(slots))


@dataclass(frozen=True)
class Reading:
    backend: str
    states: str
    written: str
    pin: int
    loss: int | None
    alarm: int | None


def replay(q, bits, *, flip=None, backend="auto", extra=2):
    """Optional single-site diagnostic after sampling the selected write."""
    commands = ops(bits)
    n = len(commands)
    if flip is not None and not 0 <= flip < n:
        raise ValueError("flip must be a zero-based write index")
    row = board(q, bits)
    mark = start(n)
    t = tempo(n)
    due = release(t)
    end = due+max(1, extra)
    edit = None if flip is None else (33*flip+32, mark+31-15*flip)
    expected = {}
    for time in range(0, end+1, 256):
        expected[time, mark+46+time, 21] = "".join(TABLE)
    states, writes = str(q), ""
    for i, g in enumerate(commands):
        a, j = 33*i, mark-15*i
        expected[a, j, 46] = word(marker(q), 46)
        expected[a, j-48, 48] = word(instruction(g), 48)
        expected[a+31, j+30, 3] = g[2]+"0"+str(q)
        w = int(g[2]) ^ q
        expected[a+32, j+29, 3] = g[:2]+str(w)
        writes += str(w)
        q = int(g[0]) ^ (int(g[1]) | (w ^ (i == flip)))
        states += str(q)
    expected[33*n, mark-15*n, 46] = word(marker(q), 46)
    expected[t-4, pin(t)-4, 9] = word(19, 8)+str(q)
    expected[t, pin(t)-17, 18] = word(KEY, 17)+str(q)
    probes = [(i, -2, 5) for i in range(end+1)]
    windows = sorted(probes+list(expected))
    method, raw = sample(row, windows, backend, flip=edit)
    obs = dict(zip(windows, raw))
    for k, value in expected.items():
        if obs[k] != value:
            raise AssertionError((k, value, obs[k]))
    loss = next((i for i, k in enumerate(probes)
                 if int(obs[k][4]) != RHYTHM >> (i % 11) & 1), None)
    alarm = next((i for i, k in enumerate(probes) if obs[k][:4] == "0011"), None)
    if (loss, alarm) != ((due, due+1) if q else (None, None)):
        raise AssertionError(("detector", loss, alarm, q, due))
    return Reading(method, states, writes, q, loss, alarm)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--q", type=int, choices=[0, 1], default=0)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--source", action="store_true")
    args = parser.parse_args()
    result = replay(args.q, args.bits, flip=args.flip)
    print(result)
    if args.source:
        raw = source(args.q, args.bits)
        print("Unedited Bobbin input length", raw.length)
        print("Generated high phases", [r.phase for r in raw.reports])
        print("Empty at", raw.empty if raw.empty is not None else "never")
        if args.flip is None and (
            result.states != "".join(str(int(x.phase == 3)) for x in raw.reports)
            or (result.alarm is None) != (raw.empty is None)
        ):
            raise AssertionError("source")


if __name__ == "__main__":
    main()
