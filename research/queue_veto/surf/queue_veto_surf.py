"""A stationary Swell alarm plus an eastern program bank on the same board.

Run the actual clock/rank searches at bounded width. The one-bit live
examples include the real late write and read at full physical times.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import islice, product

from research.flare.first.flare_first import step
from research.general.orbits.orbits import cone, sample
from research.penta.needle.penta_needle import commands
from research.queue_veto.swell.queue_veto_swell import PAIRS, board as control
from research.general.rule30.rule30 import Row
from research.general.tide_watch.tide_watch import TONE, alarm


def body(bits):
    if set(bits)-set("01"):
        raise ValueError("expected binary data")
    code = "".join("1"+c for c in bits)+"0"
    return "".join(c+str(1-int(c)) for c in code)


def program(a, b, bits):
    return (f"{a}{b}", "0", "1", "11"+body(bits), "")+("11",)*6


def walk(z, t):
    for _ in range(t):
        z ^= (z >> 1) | (z >> 2)
    return z


def rank(z, k):
    j = (z ^ walk(z, 1 << k)).bit_length()-1
    if j < 0:
        raise ValueError("extend the western search")
    return j


@cache
def shelf(bits):
    if len(bits) > 2:
        raise ValueError("replay is limited to two-bit payloads")
    patch = cone(control(0, 0), -128, 40)
    z = int(patch[::-1], 2)
    for k, c in enumerate(body(bits), 6):
        r = rank(z, k)
        z ^= (((step(z) >> r) & 1) ^ int(c)) << r
    boundary = rank(z, 6+len(body(bits)))
    return f"{z >> boundary:b}"[::-1]


def board(a, b, bits):
    x = control(a, b)
    return Row(x.data.ljust(440, "0")+shelf(bits), 0, x.left)


def replay(a, b, bits, i=0, j=0, backend="auto"):
    x = board(a, b, bits)
    z = int(x.data[::-1], 2)
    if any(step(z) >> rank(z, k) & 1 != int(c)
           for k, c in enumerate(body(bits), 6)):
        raise AssertionError("bank does not decode")
    t = 65 if a ^ i else 33
    first, second = (17, 53), (t, 35+t)
    edits = [p for p, f in ((first, i), (second, j)) if f]
    probes = sorted([(n, 6) for n in range(601)]+[first, second])
    name, cells = sample(x, [(*p, 1) for p in probes], backend, flips=edits)
    obs = dict(zip(probes, cells))
    if (int(obs[first]), int(obs[second])) != (a, b):
        raise AssertionError("wrong generated pair")
    column = "".join(obs[n, 6] for n in range(601))
    found = alarm(column)
    deviation = next((k for k, c in enumerate(column) if c != TONE[k % 22]), None)
    if (found is None) != ((a ^ i, b ^ j) == (0, 1)) or deviation != found:
        raise AssertionError((a, b, bits, i, j, found, deviation))
    return name, found


def direct(bit, backend="auto"):
    """Trace a literal payload bit on the live job without reducing any time."""
    x = board(0, 1, str(bit))
    raw = z = int(x.data[::-1], 2)
    t = 0
    probes = {}

    def read(tick, k):
        nonlocal z, t
        u = tick+1
        if u < t:
            raise AssertionError("unsorted probe")
        z = walk(z, u-t)
        t = u
        r = (38, 36, 35)[k] if k < 3 else rank(raw, k)
        probes[u, r+u] = z >> r & 1
        return probes[u, r+u]

    records = list(islice(commands(program(0, 1, str(bit)), 1, read), 9))
    if records[-1][3] != bit:
        raise AssertionError(records)
    bank = rank(raw, 8)
    write = 1+(7 << 12)
    visit = 1+records[-1][1]
    locations = [(write, write+bank), (visit, visit+bank)]
    if any(probes[pos] != bit for pos in locations):
        raise AssertionError((locations, probes))
    queries = [(*p, 1) for p in probes]
    name, cells = sample(x, queries, backend)
    if list(map(int, cells)) != list(probes.values()):
        raise AssertionError("native and packed moving reads differ")
    _, flipped = sample(x, [(*p, 1) for p in locations], backend, flip=locations[0])
    if list(map(int, flipped)) != [bit, 1-bit]:
        raise AssertionError("wrong veto response")
    return name, locations, len(queries)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for bit in (0, 1):
        for (a, b), (i, j) in product(PAIRS, PAIRS):
            name, end = replay(a, b, str(bit), i, j, args.backend)
            print(name, f"job={a}{b}", f"payload={bit}", f"edits={i}{j}", end)
        print("direct", bit, direct(bit, args.backend))
