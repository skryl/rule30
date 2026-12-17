"""A single write-side edit followed by the genuine compact reader.

Every appointment and write-mask read is recomputed on the changed row.
A separate native pass checks the raw bits at all those coordinates.
"""
from argparse import ArgumentParser
from itertools import islice

from research.general.orbits.orbits import sample
from research.penta.needle.penta_needle import commands
from research.queue_veto.surf.queue_veto_surf import board, program, rank, walk


def replay(bit, edit=False, backend="auto"):
    x = board(0, 1, str(bit))
    z = raw = int(x.data[::-1], 2)
    write = 1+(7 << 12)
    target = rank(raw, 8)
    flip = (write, write+target) if edit else None
    t = 0
    probes = {}

    def read(tick, k):
        nonlocal z, t
        u = tick+1
        if u < t:
            raise AssertionError("nonmonotone samples")
        if edit and t <= write < u:
            z = walk(z, write-t) ^ (1 << target)
            t = write
        z = walk(z, u-t)
        t = u
        r = (38, 36, 35)[k] if k < 3 else rank(raw, k)
        probes[u, r+u] = z >> r & 1
        return probes[u, r+u]

    records = list(islice(commands(program(0, 1, str(bit)), 1, read), 9))
    if records[-1][3] != (bit ^ edit):
        raise AssertionError(records)
    if probes[write, write+target] != bit:
        raise AssertionError("wrong write-side value")
    name, values = sample(x, [(*p, 1) for p in probes], backend, flip=flip)
    if list(map(int, values)) != list(probes.values()):
        raise AssertionError("native and incremental samples differ")
    return name, [(k, 1+date, extent, head, block)
                  for k, date, extent, head, block in records], len(values)


def compare(bit, backend="auto"):
    base = replay(bit, False, backend)
    altered = replay(bit, True, backend)
    for original, changed in zip(base[1][:-1], altered[1][:-1]):
        if original[2:] != changed[2:]:
            raise AssertionError((original, changed))
    if base[1][-1][3] == altered[1][-1][3]:
        raise AssertionError("target not reversed")
    return base, altered


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for bit in (0, 1):
        a, b = compare(bit, args.backend)
        print(a[0], "payload", bit)
        print("rank ordinary_tick edited_tick ordinary_head edited_head")
        for u, v in zip(a[1], b[1]):
            print(u[0], u[1], v[1], u[3], v[3])
