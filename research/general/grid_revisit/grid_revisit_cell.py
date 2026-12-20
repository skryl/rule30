"""A recurring two-bit register with editable raw cells at physical sites 6,7."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.grid_revisit.grid_revisit_quart import ENTRY, Job, _job, home
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.holly.hidden_tile_holly import COMMANDS

SOURCE = (3, 6, 7, 5)
ORDER = (0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0)
OPEN = tuple(q for i in ORDER for q in COMMANDS[i])
CLOSE = home.word(137, 9)
TONE = (1, 3, 0, 0)
EXCHANGE = (0, 3, 1, 2, 0)


def raw(s):
    if s not in range(4):
        raise ValueError("expected two bits")
    return home.word(259 + 64*(s >> 1) + 128*(s & 1), 9)


@lru_cache(maxsize=4)
def tape(jobs, backend):
    y = ""
    for a in reversed(jobs):
        n = len(y)
        y = home.preload(y, 4, TONE, backend) + CLOSE
        y = _job(a, y, backend, SOURCE, 131)
        y = home.load(OPEN, y, backend)
        if len(y) != n + a.duration + 1587:
            raise AssertionError("bad tape size")
    return y


def install(jobs, s, backend="auto", right="0"):
    y = tape(tuple(jobs), backend)
    return Row(y + raw(s), -len(y), right=right)


def replay(jobs, initial=0, backend="auto", *, right="0", changes=()):
    """Changes are (visit,site) diagnostic flips immediately after the visit."""
    jobs = tuple(jobs)
    changes = tuple(changes)
    if any(site not in (6, 7) or visit not in range(len(jobs)) for visit, site in changes):
        raise ValueError("expected a nonterminal visit and site 6 or 7")
    row = install(jobs, initial, backend, right)
    t, s = 0, initial
    windows, expected, visits, flips = [], [], [], []

    def observe(tick, site, data):
        windows.append((tick, site, len(data)))
        expected.append(data)

    for k, a in enumerate(jobs):
        observe(t, 0, raw(s))
        visits.append((t, s))
        for visit, site in changes:
            if k == visit:
                s ^= 2 if site == 6 else 1
                flips.append((t, site))
        observe(t + 273, -126, home.packet(ENTRY[s]))
        s = a.table[a.measured(s)]
        t += a.duration + 1587
        observe(t - 4, -4, CLOSE + home.packet(SOURCE[s]))
    observe(t, 0, raw(s))
    visits.append((t, s))
    engine, data = sample(row, windows, backend, flips=flips)
    for window, actual, reference in zip(windows, data, expected, strict=True):
        if actual != reference:
            raise AssertionError((window, actual, reference))
    return engine, tuple(visits)


def exchange(n):
    return tuple(Job(str(i % 2), table=EXCHANGE) for i in range(n))


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("steps", type=int)
    args.add_argument("--initial", type=int, default=0)
    args.add_argument("--flip", nargs=2, action="append", type=int, metavar=("VISIT", "SITE"))
    app = args.parse_args()
    engine, visits = replay(exchange(app.steps), app.initial, changes=app.flip or ())
    print(engine)
    for k, (t, s) in enumerate(visits):
        print(f"visit {k} tick {t} sites 6,7 = {s:02b}")


if __name__ == "__main__":
    main()
