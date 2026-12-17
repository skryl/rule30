"""One whole Twin instruction on a single Rule 30 installation."""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.twin.double_relay_bobbin_track_twin import rows
from research.moving_reel.spool.moving_reel_spool import Pass, compact, orbit, step
from research.two_ray.overview.two_ray import EXAMPLE, State, validate


def frames(table, word):
    """Four clock lanes. Each ordered pair of tested tokens adds one frame."""
    mode = table[word[0]].kind
    data = [v for x in word for v in (None, x, None, None)]+[None]*4
    if mode == "prefix":
        left = word[:next(i for i, x in enumerate(word) if x % 9 == 3)]
        active = [x for x in left if table[x].flag]
        data.extend(None for _ in active for _ in active)
    if mode != "halt":
        for x in word:
            c = table[x]
            options = []
            if mode == "prefix" and c.flag:
                data.extend([None, None])
            for a, b in ((0, 0), (1, 1), (1, 0), (0, 1)):
                value = c.low
                if mode == "prefix":
                    value = tuple(z for y in (c.high if a else c.low)
                                  for z in (table[y].high if b else table[y].low))
                assert len(value) <= 2
                options.append(value)
            for i in range(2):
                data.extend(v[i] if i < len(v) else None for v in options)
    return data+[len(table)]*4


def replay(table, word, backend="auto", *, full=False):
    data = frames(table, word)
    n = len(word)
    assert len(data) <= n*n+14*n+8
    name, read = orbit(len(table), data, backend, full=full)
    assert read[1:4*n+2:4] == tuple(word)+(None,)
    selected = tuple(x for x in read[::4] if x is not None)
    expected = step(table, word)
    if table[word[0]].kind == "prefix":
        expected = step(table, expected)
    assert selected == expected+(len(table),)
    return Pass(name, len(data), selected[:-1])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    s = State(0, args.x, args.y)
    validate(EXAMPLE, s)
    print(replay(rows(EXAMPLE), compact(s), full=args.full))
