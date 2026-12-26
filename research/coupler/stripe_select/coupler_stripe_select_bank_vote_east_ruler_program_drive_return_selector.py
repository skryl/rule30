"""Replay the rank selector and the adaptable rank-pair bank."""

from argparse import ArgumentParser
from itertools import product
from subprocess import run

from research.general.orbits.orbits import EXE, suffix
from research.general.rule30.rule30 import Row


def discover(executable, backend="auto"):
    """Filter the static search results by a fixed downstream XOR receiver."""
    raw = run([executable, backend], capture_output=True, text=True, check=True)
    engine, *lines = raw.stdout.splitlines()
    hits = []
    for line in lines:
        t, mask, a, b = map(int, line.split())
        base = {0} | {-15-i for i in range(mask.bit_length()) if mask >> i & 1}
        possible = set(range(1, 257))
        for p, q, u, v in product(range(2), repeat=4):
            pins = (-15, -16, -a, -b)
            sites = base | {j for j, z in zip(pins, (p, q, u, v)) if z}
            row = Row("".join(str(int(i in sites)) for i in range(-33, 1)), start=-33)
            windows = [(t+i, t+i-33, 1) for i in sorted(possible)]
            _, data = suffix(row, windows, backend)
            wanted = u if p == q else v
            possible = {i for i, x in zip(sorted(possible), data) if int(x) == wanted}
            if not possible:
                break
        hits.extend((t, mask, a, b, t+i) for i in sorted(possible))
    return engine, hits


def panel(p, q, a, b, e, g=0, z=0):
    """Return the initial row in physical order, including two storage sites."""
    data = [0]*36
    for i in (0, -17, -18, -19, -21, -22, -23, -24, -26):
        data[35+i] = 1
    for i, x in zip((-15, -16, -29, -32, -33, -34, -35), (p, q, a, b, e, g, z)):
        data[35+i] = x
    return Row("".join(map(str, data)), start=-35)


def marker(start, word):
    """Rightmost moving site that differs from its initial value."""
    return max(j-len(word)+1 for j, (x, y) in enumerate(zip(start, word)) if x != y)


def check_selector(backend="auto", rounds=3):
    if rounds <= 0:
        raise ValueError("positive number of rounds required")
    offsets = (0, 64, 128, 129, 256, 512, 1024, 2048, 2049, 2240, 2241, 4096)
    dates = [8192*m+t for m in range(rounds) for t in offsets] + [8192*rounds]
    windows = [(t, t-35, 36) for t in dates]
    controls = set()
    for p, q, a, b, e, g, z in product(range(2), repeat=7):
        engine, samples = suffix(panel(p, q, a, b, e, g, z), windows, backend)
        data = dict(zip(dates, samples))
        for m in range(rounds):
            t = 8192*m

            def bit(u, site):
                return int(data[t+u][35+site])

            if data[t] != panel(p, q, a, b, e, g, z).data:
                raise AssertionError("bad start")
            c = bit(129, -16)
            if bit(128, -15) != p or bit(128, -16) != 1-q or c != int(p == q):
                raise AssertionError("failed first two ranks")
            address = -29 if c else -32
            table = a if c else b
            levels = [marker(data[t], data[t+(64 << i)]) for i in range(6)]
            if (levels[:2] != [-15, -16] or levels[5] != address or
                    any(y >= x for x, y in zip(levels, levels[1:]))):
                raise AssertionError(("marker positions", levels))
            if (bit(2048, -29), bit(2048, -32)) != (a ^ c, b ^ (1-c)):
                raise AssertionError("exactly one update required")
            updated = bit(2048, address)
            if (updated != 1-table or bit(2048, address+1) or bit(4096, address) != table or
                    bit(2049, address-1) != updated ^ bit(2048, address-1)):
                raise AssertionError("selected transfer")
            out = bit(2240, -33)
            if out != e ^ table or bit(2241, -35) != bit(2240, -35) ^ (bit(2240, -34) | out):
                raise AssertionError("fixed-ray receiver")
            carry = (1-p)*(1-q)*int(e == (a & b)) | p*q*(1-b)
            cross = (1-p)*(1-q)
            bias = cross*(1-a)*(1-b)*e | p*q*e
            controls.add((carry, cross, bias))
            g, z = g ^ carry, z ^ (g & cross) ^ bias
            if data[t+8192] != panel(p, q, a, b, e, g, z).data:
                raise AssertionError("persistent western state")
    return engine, 128, rounds, len(controls)


def check_routing(backend="auto", rounds=5):
    """A physical address computed at the previous launch drives the next write."""
    if rounds <= 1:
        raise ValueError("two or more rounds required")
    outcomes = set()
    for a, g, z, u, v, w in product(range(2), repeat=6):
        tape = Row(f"{w}{v}{u}"+panel(0, 0, a, 1, 0, g, z).data, start=-38)
        write, read = (348, 1068) if a else (788, 1352)
        dates = [8192*m+t for m in range(rounds) for t in (0, write, read, 2240)]
        engine, samples = suffix(tape, [(t, t-38, 39) for t in dates], backend)
        data = dict(zip(dates, samples))
        for m in range(rounds):
            start = 8192*m
            w, v, u, old_z, old_g = map(int, data[start][:5])
            if (old_g, old_z) != (g, z):
                raise AssertionError("address state not carried between launches")
            if data[start+write][1:3] != f"{v^(1-g)}{u^g}":
                raise AssertionError("persistent address write")
            expected = w ^ (g ^ z if a else 1) ^ (u if g else v)
            if int(data[start+read][0]) != expected:
                raise AssertionError("persistent address readout")
            answer = int(data[start+2240][5])
            if answer != a:
                raise AssertionError("bad first readout")
            nxt = g ^ (1-answer)
            outcomes.add((g, nxt))
            z, g = z ^ g, nxt
    return engine, 64, rounds, sorted(outcomes)


def check_path(backend="auto"):
    """Load rank 13 after the dynamic selector and follow two successive launches."""
    east = "1101"+panel(0, 0, 0, 1, 0, 1, 0).data
    word = east.rjust(128, "0")
    row = Row(word, start=-127)
    period = 64 << 13
    _, (later,) = suffix(row, [(period, period-127, 128)], backend)
    site = marker(word, later)
    if not -126 <= site < -39:
        raise AssertionError("unexpected first address")
    launches = [1352, 8192+1352, period+1352]
    visits = []
    for literal in "01":
        base = word[:127+site]+literal+word[128+site:]
        times = [s+i for s in launches for i in range(300)]
        engine, views = suffix(Row(base, start=-127), [(t, t-127, 128) for t in times],
                               backend)
        history = dict(zip(times, views))
        data = []
        for start in launches:
            t, i = start, -38
            while i >= site:
                first = history[t]
                while history[t][128+i] == "1":
                    t += 1
                i -= 1
                t += 1
                if int(history[t][127+i]) != int(first[127+i]) ^ int(first[128+i]):
                    raise AssertionError("wrong handoff")
            data.append((t-start, int(first[127+site]), int(history[t][127+site] == "0")))
        if data[0][0] != data[2][0] or any(data[0][j] == data[2][j] for j in (1, 2)):
            raise AssertionError("missed temporal complement")
        visits.append(data)
    for x, y in zip(*visits):
        if x[0] != y[0] or any(x[j] == y[j] for j in (1, 2)):
            raise AssertionError("literal did not steer")
    return engine, site, visits


def row_of(sites, width):
    return Row("".join(str(int(i in sites)) for i in range(1-width, 1)), start=1-width)


def load(bits, backend="auto", width=64):
    """Install only literal bits, never the result of a requested write."""
    sites = {0}
    positions = []
    for k, b in enumerate(bits):
        t = 64 << k
        while True:
            row = row_of(sites, width)
            _, (view,) = suffix(row, [(t, t+row.start, width)], backend)
            if view != row.data:
                break
            width *= 2
        slot = marker(row.data, view)
        if positions and slot >= positions[-1]:
            raise AssertionError("rank already occupied")
        positions.append(slot)
        if b:
            sites.add(slot)
    return row_of(sites, width), positions


def check_bank(pairs, backend="auto"):
    """Replay all writes on the final, unedited row and check their first arrival."""
    bits = [z for b, d in pairs for z in (0, b, d)]
    row, positions = load(bits, backend)
    dates = {64 << k for k in range(len(bits))}
    for k in range(2, len(bits), 3):
        wait = (positions[k-1]-positions[k]+1)//2
        dates.update((64 << k)+v for v in range(wait+1))
    dates = sorted(dates)
    engine, frames = suffix(row, [(t, t+row.start, len(row.data)) for t in dates], backend)
    data = dict(zip(dates, frames))
    for k, site in enumerate(positions):
        if marker(row.data, data[64 << k]) != site or row[site] != bits[k]:
            raise AssertionError("final row changed the requested rank")
        if k % 3 == 2:
            source = positions[k-1]
            wait = (source-site+1)//2
            b, d = bits[k-1], bits[k]
            t = 64 << k
            if int(data[t][source-row.start]) != b:
                raise AssertionError("source changed")
            trace = [int(data[t+v][site-row.start]) for v in range(wait+1)]
            if trace != [1-d]*wait + [(1-d) ^ b]:
                raise AssertionError("rank-to-rank operation")
    return engine, positions


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--search", help="path to compiled native/ruler_selector.cpp")
    args = cli.parse_args()
    if args.backend == "auto" and not EXE.is_file():
        cli.error("build orbit_fast")
    if args.search:
        print("Selector search", discover(args.search, args.backend))
    print("Board replay", check_selector(args.backend))
    print("Stateful routing", check_routing(args.backend))
    print("Deep literal", check_path(args.backend))
    print("Rank pairs", check_bank(list(product(range(2), repeat=2)), args.backend))
