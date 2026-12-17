"""Halve a generated 010 prefix, rewrite 01 pairs and test the last phase."""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.cyclic.scan.cyclic_scan import match
from research.cyclic.scan_hub.cyclic_scan_hub import Plan, layout, seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary
from research.watch_head_canal.meter.watch_head_canal_meter import RHYTHM


def tape(k, bits):
    if not isinstance(k, int) or k < 0:
        raise ValueError("use a nonnegative number of halvings")
    return "010"*(6 << k)+"".join("0"+b for b in binary(bits))


def parse(k, m, word):
    prefix = tape(k, "")
    tail = binary(word)[len(prefix):]
    if not word.startswith(prefix) or len(tail) % 2 or "1" in tail[::2]:
        raise ValueError("expected 010 prefix followed by 0b pairs")
    bits = tail[1::2]
    if not 0 <= m <= len(bits):
        raise ValueError("invalid record count")
    return "0"*(k*m)+bits[:m], Plan(bits[m:], (), (("nor", 0),))


@dataclass(frozen=True)
class Audit:
    layers: tuple
    singleton: int
    phase: int
    empty: int | None


def source(k, bits):
    """Count actual commands and compare every complete rewrite."""
    queue = deque(tape(k, bits))
    count = 0

    def consume(n):
        nonlocal count
        for _ in range(n):
            if queue.popleft() == "1":
                queue.extend(("0", "01")[count % 2])
            count += 1

    layers = []
    for r in range(k, -1, -1):
        consume(len(queue))
        literal = "".join(queue)
        match((count % 2, literal), (0, "010"*(3 << r)+"01"*bits.count("1")), "pass")
        layers.append((count, literal))
    consume(len(queue))
    match("".join(queue), "01001"+"0"*bits.count("1"), "last triples")
    consume(len(queue))
    match("".join(queue), "001", "phase decision")
    consume(2)
    last, phase = count, count % 2
    match(("".join(queue), phase), ("1", bits.count("1") % 2), "singleton")
    match(last+2, (36 << k)+2*len(bits)+(2*k+3)*bits.count("1"), "command")
    consume(2)
    match(("".join(queue), count % 2), ("1" if phase else "", phase), "continuation")
    return Audit(tuple(layers), last, phase, None if phase else count)


@dataclass(frozen=True)
class Report:
    audit: Audit
    contacts: tuple
    tick: int
    site: int
    first: int | None


def replay(k, bits, *, m=1, flip=False, backend="auto"):
    word = tape(k, bits)
    digits, plan = parse(k, m, word)
    if bits[:m].count("1") in range(2, m+1, 2):
        raise ValueError("eastern bank must be empty or have odd weight")
    q = layout(len(digits), plan)
    row = seed(digits, plan)
    n = len(digits)
    t = q.s+9*len(plan.pins)
    j = q.origin-7*len(plan.pins)
    stop = q.normal+73
    reads = [(t, j-7, 8)]
    for i in range(k+1):
        time = 221*n+14076*i*m+471
        for h in range(m):
            ray = q.origin-149-14076*k*m-(221*n+14076*h+486)
            reads.append((time, ray+time-2, 3))
    reads.extend((q.s+9*i+2, q.origin-7*(i+1), 1) for i in range(len(plan.pins)))
    requests = sorted(reads+[(tick, -26, 1) for tick in range(stop+1)])
    _, values = sample(row, requests, backend, flip=(t, j) if flip else None)
    data = {key: val for key, val in zip(requests, values, strict=True) if key[1] != -26}
    clock = "".join(val for key, val in zip(requests, values, strict=True) if key[1] == -26)
    first = clock.find("00")+1 or None
    match(clock[:first], (RHYTHM*(stop//13+1))[:stop+1][:first], "clock")

    audit = source(k, bits)
    contacts = []
    for i, (cmd, literal) in enumerate(audit.layers):
        records = [data[r] for r in reads[1+i*m:1+(i+1)*m]]
        flags = "".join(r[2] for r in records)
        pairs = "".join(r[:2] for r in records if r[2] == "1")
        match(flags, bits[:m], "occupancy")
        match("010"*(3 << (k-i))+pairs+"01"*bits[m:].count("1"), literal, "regeneration")
        contacts.append((cmd, 221*n+14076*i*m+471, pairs))
    match("".join(data[r] for r in reads[1+(k+1)*m:]), bits[m:], "west")
    match(data[t, j-7, 8][::7], "1"+str(audit.phase), "raw singleton")
    match(first, stop if (audit.empty is not None) ^ flip else None, "alarm")
    return Report(audit, tuple(contacts), t, j, first)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("k", type=int)
    p.add_argument("bits")
    p.add_argument("--east", type=int, default=1)
    p.add_argument("--flip", action="store_true")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    z = replay(a.k, a.bits, m=a.east, flip=a.flip, backend=a.backend)
    for cmd, tick, pairs in z.contacts:
        print(f"After {cmd} pops, tick {tick}, eastern pairs {pairs or 'empty'}")
    print(f"Command {z.audit.singleton}, phase {z.audit.phase} at ({z.site}, {z.tick})")
    print(f"First 00 at -26 ends at {z.first}")
