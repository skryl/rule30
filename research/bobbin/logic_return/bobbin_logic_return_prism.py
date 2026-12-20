"""Connect both data paths of a Bobbin middle and terminal, then replay the autonomous calls."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import subprocess
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.bobbin.logic_return.bobbin_logic_return_fold import drive, shifted, spell, sweep

# Clock.eight. The shared terminal forces the zero input into the first
# group and the one input into the second group (Orbit.screened).
EXITS = ('3213002004', '3213034241', '3213034243', '3213034440', '3213034444',
         '4034444132', '4034444133', '4034444444')
ENTRIES = tuple(drive('3'+e, UNIT*(3 if i < 5 else 1))[0][:10]
                for i, e in enumerate(EXITS))


class Job(NamedTuple):
    name: str
    x: str
    y: str
    p: str
    q: str

    def command(self):
        return ' '.join(self)


def jobs(rows):
    """Read the normalized terminal table emitted by tail_clock.cpp."""
    groups = defaultdict(dict)
    for row in rows:
        index, r, w, path, end = row.split()
        i = int(index)
        if not 0 <= i < len(EXITS) or len(r) != 1 or set(r+w+path+end)-set('01234'):
            raise ValueError('invalid terminal record')
        if drive(path, spell(int(r), w)) != (EXITS[i], end):
            raise ValueError('terminal path or remaining word mismatch')
        if i in groups[r, w]:
            raise ValueError('duplicate terminal path')
        groups[r, w][i] = path
    for (r, w), prefixes in groups.items():
        for i, p in prefixes.items():
            for j, q in prefixes.items():
                if i < 5 <= j:
                    yield Job(f'{r}:{w}:{i}:{j}', ENTRIES[i], ENTRIES[j], p, q)


class Controls(NamedTuple):
    middle: str
    last: str


def controls(job, word):
    """tail_search supplies the middle's image at the first inlet of 4."""
    r, last, _, _ = job.name.split(':')
    m = spell((4-int(r)) % 5, shifted(word, -int(job.x[0])))
    for x, p in ((job.x, job.p), (job.y, job.q)):
        if drive(x, m)[0] != p:
            raise ValueError('middle did not produce both target paths')
    return Controls(m, spell(int(r), last))


class Model(NamedTuple):
    phase: int
    head: str
    active: str
    middle: str
    passive: str
    last: str

    def target(self):
        return (self.phase == 3 and not self.head and self.active == UNIT and
                self.passive == '2'*5)

    def locked(self):
        return self.phase == 4 and '3' not in self.head+self.middle+self.last

    def advance(self):
        x, h = sweep(self.phase, self.head)
        i, b = sweep(x, self.active)
        p, m = sweep(x, self.middle)
        j, v = sweep(p, self.passive)
        q, t = sweep(p, self.last)
        if x != i or p != j:
            return None
        return Model(q, h, b, m, v, t)


def replay(c, bit, steps):
    """Orbit.test with the reason for stopping and the number of sweeps."""
    s = Model(3, UNIT*(1 if bit else 3), UNIT*5, c.middle, '2', c.last)
    for i in range(steps):
        if s.target():
            return 'target', i
        if s.locked():
            return 'locked', i
        s = s.advance()
        if s is None:
            return 'drift', i
    return 'open', steps


def read_hits(tasks, rows, mass):
    counts = Counter()
    finished = set()
    for row in rows:
        fields = row.split()
        if fields[0] == 'hit':
            _, name, n, *words = fields
            word = ''.join(words)
            if name in finished or len(word) != int(n) or len(word) > mass:
                raise ValueError('invalid middle hit')
            counts[name] += 1
            yield controls(tasks[name], word)
        else:
            name, kind, bound, probes, _, label, matches = fields
            if ((kind, probes, label) != ('mass<=', 'candidates', 'hits') or
                    name in finished or int(bound) != mass or int(matches) != counts[name]):
                raise ValueError('inconsistent middle summary')
            finished.add(name)
    if finished != set(tasks):
        raise ValueError('incomplete middle search')


def report(tasks, rows, mass, steps):
    seen = set()
    outcomes = Counter()
    hits = latest = 0
    survivors = []
    for c in read_hits(tasks, rows, mass):
        hits += 1
        if c in seen:
            continue
        seen.add(c)
        arms = [replay(c, b, steps) for b in (False, True)]
        outcomes.update(reason for reason, _ in arms)
        rejected = [i for reason, i in arms if reason in ('drift', 'locked')]
        if rejected:
            latest = max(latest, min(rejected))
        else:
            survivors.append((c, arms))
    return hits, len(seen), dict(sorted(outcomes.items())), latest, survivors


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('terminals', type=Path)
    parser.add_argument('--mass', type=int, default=20)
    parser.add_argument('--steps', type=int, default=20)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--jobs', action='store_true')
    mode.add_argument('--runner', type=Path)
    mode.add_argument('--results', type=Path)
    args = parser.parse_args()
    if not 0 <= args.mass <= 26 or args.steps < 1:
        parser.error('expected mass 0..26 and positive replay length')
    tasks = {j.name: j for j in jobs(args.terminals.read_text().splitlines())}
    commands = ''.join(j.command()+'\n' for j in tasks.values())
    if args.jobs:
        print(commands, end='')
        return
    if args.runner:
        lines = subprocess.run([str(args.runner.resolve()), str(args.mass)], text=True,
                               input=commands, stdout=subprocess.PIPE, check=True).stdout.splitlines()
    else:
        lines = args.results.read_text().splitlines()
    hits, unique, outcomes, latest, remaining = report(tasks, lines, args.mass, args.steps)
    print(f'jobs {len(tasks)}   hits {hits}   distinct {unique}')
    print('arms', outcomes)
    print(f'latest first rejection {latest}   unexcluded {len(remaining)}')
    for c, arms in remaining:
        print(sweep(0, c.middle), sweep(0, c.last), arms)


if __name__ == '__main__':
    main()
