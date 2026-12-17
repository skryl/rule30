"""A five-sample listener using only the conjunction of sites 0 and 2."""
from argparse import ArgumentParser
from collections.abc import Iterable, Iterator

from research.compass_queue.flare_panel import compass_queue_flare_panel as panel
from research.forward_loom.pocket.forward_loom_pocket import install
from research.general.orbits.orbits import sample

CYCLE = "01101011100"


def windows(length: int) -> frozenset[int]:
    if not 1 <= length <= 11:
        raise ValueError("length must be between 1 and 11")
    return frozenset(int((CYCLE*2)[i:i+length], 2) for i in range(11))


FIVE = windows(5)


def reports(stream: Iterable[int]) -> Iterator[int]:
    """End indices, relative to the first sample. No assumed start phase."""
    code = 0
    for t, bit in enumerate(stream):
        if bit not in (0, 1):
            raise ValueError("expected bits")
        code = (2*code+bit) & 31
        if t >= 4 and code not in FIVE:
            yield t


def first_four(stream: Iterable[int]) -> int | None:
    """For a listener present from initialization, 0100 suffices."""
    code = 0
    for t, bit in enumerate(stream):
        if bit not in (0, 1):
            raise ValueError("expected bits")
        code = (2*code+bit) & 15
        if t >= 3 and code == 4:
            return t
    return None


def observe(word: str, end: int, family="panel", backend="auto"):
    """Record the raw physical bit first. No command reader or timing table."""
    if family not in ("panel", "pocket"):
        raise ValueError("unknown family")
    seed = panel.board(word) if family == "panel" else install(word, backend).row
    engine, rows = sample(seed, ((t, 0, 3) for t in range(end+1)), backend)
    return engine, bytes(r[0] == r[2] == "1" for r in rows)

def certificates():
    """Reproduce ChorusTable by enumerating both free neighbors."""
    slots = range(11)

    def images(v):
        for low in range(2):
            for high in range(2):
                full = v + 8*high
                yield ((2*full+low) ^ (full | full >> 1)) & 7

    def pack(sets):
        return sum(1 << (8*p+v) for p in slots for v in sets[p])

    valid = [{v for v in range(8) if (v & 5 == 5) == (bit == "1")}
             for bit in CYCLE]
    past = future = valid
    tables = [pack(valid)]
    for _ in range(4):
        past = [valid[p] & {y for x in past[p-1] for y in images(x)} for p in slots]
        tables.append(pack(past))
    for _ in range(2):
        future = [{x for x in valid[p] if future[(p+1) % 11].intersection(images(x))}
                  for p in slots]
        tables.append(pack(future))
    forced = [past[p] & future[p] for p in slots]
    if any(len(s) != 1 for s in forced):
        raise AssertionError("ambiguity in the three-cell reconstruction")
    return tables, tuple(next(iter(s)) for s in forced)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="10")
    parser.add_argument("--family", choices=("panel", "pocket"), default="panel")
    parser.add_argument("--end", type=int, default=512)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--tables", action="store_true")
    args = parser.parse_args()
    if args.tables:
        masks, forced = certificates()
        print(*(hex(x) for x in masks), sep="\n")
        print("forced triples", *forced)
        return
    if not 0 <= args.start <= args.end:
        parser.error("need 0 <= start <= end")
    engine, stream = observe(args.word, args.end, args.family)
    print(f"{engine}, sites 0 AND 2, ticks {args.start} through {args.end}")
    if args.start == 0:
        print("first 0100", first_four(stream))
    hits = list(reports(stream[args.start:]))
    print("reports in replay", len(hits))
    if hits:
        t = args.start + hits[0]
        print("first completed window", t, "".join(map(str, stream[t-4:t+1])))
        print("first dates", *(args.start+k for k in hits[:8]))


if __name__ == "__main__":
    main()
