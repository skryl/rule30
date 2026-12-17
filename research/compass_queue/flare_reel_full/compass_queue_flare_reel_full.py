"""Reel Full. All finite binary inputs to cyclic tag (00,01).

The loader copies one literal per bit. The horizon and physical sample
sites depend on length alone. No source transitions run before sampling.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end
from research.compass_queue.flare_reel.compass_queue_flare_reel import due, slot, width
from research.compass_queue.flare_spool.compass_queue_flare_spool import LEFT, RIGHT, PROGRAM
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def port(n, i):
    lane = i if n % 2 == 0 and i % 2 else n+1+i
    return slot(n, lane)+(0 if i % 2 else 30)


def install(word):
    n = len(binary(word))
    extent = 286*(2*n+1)**2
    period = "".join(bit(64+i) for i in range(143))
    body = list((period*(1+extent//143))[:extent+1])
    body[286*width(n)] = "0"
    for i, b in enumerate(word):
        body[port(n, i)-26] = b
    return Row("".join(body), 26, LEFT, RIGHT)


def tick(n, j):
    if not j:
        return 0
    if j <= 4*n:
        return 143*((j-1)//2)+(126 if j % 2 else 132)
    return due(n)+11*j+j % 2


def queries(n):
    out = [(t, 1, 3) for t in range(tick(n, 4*n+8)+1)]
    for j in range(4*n+1):
        t = tick(n, j)
        out += [(t, port(n, i)+t-2, 3) for i in range(n)]
    for j in range(4*n+1, 4*n+9):
        out.append((tick(n, j), 9, 1))
    return sorted(out)


def row_at(n, j, d):
    t = tick(n, j)
    records = [d[t, port(n, i)+t-2] for i in range(n)]
    inputs = "".join(r[2] for r in records)
    pairs = tuple(r[1:] if i % 2 else r[:2] for i, r in enumerate(records))
    return inputs, pairs


def gather(pairs):
    return "".join(w for w in pairs if w[0] == "0")


def output(phase, bits):
    return "".join(PROGRAM.rules[(phase+i) % 2] for i, b in enumerate(bits) if b == "1")


def patch(phase, bits, j):
    return bits[j:]+output(phase, bits[:j])


@dataclass(frozen=True)
class Contact:
    tick: int
    phase: int
    tape: str
    pairs: tuple[str, ...]


@dataclass(frozen=True)
class Reading:
    runner: str
    contacts: tuple[Contact, ...]
    clock: str
    vertical: int | None
    horizontal: int | None


def read(n, d):
    out = []
    for j in range(4*n+9):
        t = tick(n, j)
        phase = j % 2
        pairs = ()
        if j <= 4*n:
            inputs, records = row_at(n, j, d)
            if j:
                pairs = records
            fresh = gather(pairs)
            if j == n:
                count = fresh.count("1")
            if j <= n:
                tape = patch(0, inputs, j)
            elif j <= n+len(fresh):
                tape = patch(n % 2, fresh, j-n)
            elif n % 2:
                tape = "0"*(2*fresh.count("1")-(j-n-len(fresh)))
            else:
                tape = ("01"*fresh.count("1"))[phase:]
        else:
            phase = int(d[t, 9])
            tape = ("01"*count)[phase:]
        out.append(Contact(t, phase, tape, pairs))
        if not tape:
            break
    return tuple(out)


def replay(word, *, backend="auto"):
    n = len(binary(word))
    requests = queries(n)
    runner, bits = sample(install(word), requests, backend)
    d = {(t, x): b for (t, x, _), b in zip(requests, bits)}
    stop = tick(n, 4*n+8)+1
    clock = "".join(d[t, 1][1] for t in range(stop))
    horizontal = next((t for t in range(stop) if d[t, 1] == "000"), None)
    vertical = first_end(clock, "00")
    events = read(n, d)
    # Only now run the source and compare all contacts and sampled rows.
    assert [(e.phase, e.tape) for e in events] == list(PROGRAM.states(word, 4*n+8))
    for j in range(4*n+1):
        original, pairs = row_at(n, j, d)
        assert original == word and clock[tick(n, j)] == "0"
        if j:
            assert gather(pairs) == events[n].tape
            for i, pair in enumerate(pairs):
                assert (pair[0] == "0") == (word[i] == "1")
                if word[i] == "1":
                    assert pair == PROGRAM.rules[i % 2]
    beat = (BEAT*(stop//11+1))[:stop]
    assert clock[:vertical] == beat[:vertical]
    if events[-1].tape:
        assert horizontal is None and vertical is None
    else:
        assert events[-1].tick < horizontal == due(n)-1
        assert vertical == due(n) and beat[vertical] == "1"
    return Reading(runner, events, clock, vertical, horizontal)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    r = replay(args.word, backend=args.backend)
    print(r.runner, args.word or "ε")
    print("command tick phase tape adjacent pairs")
    for j, e in enumerate(r.contacts):
        print(j, e.tick, e.phase, e.tape or "ε", *e.pairs)
    print("first 000 at sites 1 through 3", r.horizontal)
    print("first 00 at site 2", r.vertical)
