"""A generated vector of independently readable bits and a fixed alarm.

By default each 10 or 01 source pair installs a single literal. With
--after D, start with 10 throughout, consume all original symbols and
D generated pairs, then edit only the requested pending bits at once.
"""

from argparse import ArgumentParser

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.compass_queue.flare_spool.compass_queue_flare_spool import Contact, LEFT, PROGRAM, RIGHT, Reading
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def source(v):
    return "".join("01" if b == "1" else "10" for b in v)


def written(v):
    return "".join("0"+b for b in v)


def width(n):
    return (2*n+1)*n


def due(n):
    return 50+572*width(n)


def slot(n, i):
    return 128+286*(2*n+1)*i


def install(word):
    if not binary(word) or word != source(word[1::2]):
        raise ValueError("expected a nonempty sequence of 10 or 01 pairs")
    v = word[1::2]
    n = len(v)
    body = [bit(64+i) for i in range(286*width(n))]+["0"]
    for i, b in enumerate(v):
        body[slot(n, i)-26] = b
    return Row("".join(body), 26, LEFT, RIGHT)


def tick(n, j):
    p, phase = divmod(j, 2)
    if p < 2*n:
        return 143*p+11+11*phase
    return due(n)+11*(p-2*n)+phase


def site(n, j):
    p, phase = divmod(j, 2)
    if p < n:
        return slot(n, p)+tick(n, j)
    if p < 2*n:
        return slot(n, p-n)+tick(n, j) if phase else 2
    return 9


def unpack(v, j):
    """A direct formula for the tape during the two finite passes."""
    n = len(v)
    p, phase = divmod(j, 2)
    if p < n:
        tape = source(v[p:])+written(v[:p])
        return tape[phase:]+("00" if phase and v[p] == "0" else "")
    i = p-n
    return (written(v[i:])+"01"*v[:i].count("1"))[phase:]


def queries(n):
    requests = [(t, 2, 1) for t in range(due(n)+46)]
    for j in range(4*n):
        t = tick(n, j)
        requests.extend((t, slot(n, i)+t, 1) for i in range(n))
    requests.extend((tick(n, j), 9, 1) for j in range(4*n, 4*n+8))
    return sorted(requests)


def read(n, d):
    """Only the width and actual samples. Save one count for the loop."""
    out = []
    for j in range(4*n+8):
        t = tick(n, j)
        if j < 4*n:
            phase = j % 2
            v = "".join(str(d[t, slot(n, i)+t] ^ (1-phase)) for i in range(n))
            tape = unpack(v, j)
            if j == 4*n-1:
                count = v.count("1")
        elif d[t, 2]:
            phase = d[t, 9]
            tape = ("01"*count)[phase:]
        else:
            out.append(Contact(t, 0, None, None, ""))
            break
        x = site(n, j)
        head = d[t, x]
        assert str(head) == tape[0]
        out.append(Contact(t, phase, x, head, tape))
    return tuple(out)


def replay(vector, *, after=None, backend="auto"):
    if not binary(vector):
        raise ValueError("expected at least one data bit")
    n = len(vector)
    initial = vector
    changes = []
    if after is not None:
        if natural(after) >= n or "1" in vector[:after]:
            raise ValueError("only pending pairs may be edited")
        initial = "0"*n
        t = 143*(n+after)
        changes = [(t, slot(n, i)+t) for i, b in enumerate(vector) if b == "1"]
    windows = queries(n)
    runner, bits = sample(install(source(initial)), windows, backend, flips=changes)
    d = {(t, x): int(b) for (t, x, _), b in zip(windows, bits)}
    trace = "".join(str(d[t, 2]) for t in range(due(n)+46))
    first = first_end(trace, "00")
    contacts = read(n, d)
    # Cross-check against the source only after observing the orbit.
    switched = 0 if after is None else 2*(n+after)
    before = list(PROGRAM.states(source(initial), switched))
    rest = list(PROGRAM.states(source(vector), 4*n+7))
    if after is not None:
        assert before[-1] == (0, "00"*(n-after))
        assert rest[switched] == (0, written(vector[after:]))
    assert [(c.phase, c.tape) for c in contacts] == before[:switched]+rest[switched:]
    for j in range(4*n):
        v = initial if j < switched else vector
        t = tick(n, j)
        for i, b in enumerate(v):
            assert d[t, slot(n, i)+t] == int(b) ^ (1-j % 2)
    assert first == (None if "1" in vector else due(n))
    beat = (BEAT*(len(trace)//11+1))[:len(trace)]
    assert trace[:first] == beat[:first]
    if first is not None:
        assert first == contacts[-1].tick and beat[first] == "1"
    return Reading(runner, contacts, trace, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("vector", help="0 for a 10 pair, 1 for a 01 pair")
    parser.add_argument("--after", type=int, help="edit after D generated pairs")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    run = replay(args.vector, after=args.after, backend=args.backend)
    v = args.vector
    print(run.runner, source(v) if args.after is None else "10"*len(v))
    if args.after is not None:
        t = 143*(len(v)+args.after)
        print("edit at tick", t, "sites",
              [slot(len(v), i)+t for i, b in enumerate(v) if b == "1"])
    print("command tick phase site head tape")
    for i, e in enumerate(run.contacts):
        print(i, e.tick, e.phase, e.site, e.raw, e.tape or "ε")
    print("first 00 at site 2", run.first)
