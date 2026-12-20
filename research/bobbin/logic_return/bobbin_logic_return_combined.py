"""Test one unsplit Bobbin control on two autonomous pops with arbitrary output."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import subprocess
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.bobbin.logic_return.bobbin_logic_return_fold import sweep
from research.bobbin.logic_return.bobbin_logic_return_prism import ENTRIES, EXITS, Job, read_hits


def jobs():
    """Use tail_search's middle format with empty terminal and displacement zero."""
    for i in range(5):
        for j in range(5, 8):
            yield Job(f'0::{i}:{j}', ENTRIES[i], ENTRIES[j], EXITS[i], EXITS[j])


class Model(NamedTuple):
    phase: int
    head: str
    bulk: str
    control: str

    def target(self):
        return self.phase == 3 and not self.head and self.bulk == UNIT

    def locked(self):
        return self.phase == 4 and '3' not in self.head+self.control

    def advance(self):
        x, h = sweep(self.phase, self.head)
        y, u = sweep(x, self.bulk)
        if x != y:
            return None
        p, c = sweep(x, self.control)
        return Model(p, h, u, c)


def replay(control, bit, steps):
    """Check the initial state and each of the first steps updates for a target."""
    state = Model(3, UNIT*(1 if bit else 3), UNIT*5, control)
    for i in range(steps+1):
        if state.target():
            return 'target', i, state.control
        if i == steps:
            return 'open', i, None
        if state.locked():
            return 'locked', i, None
        state = state.advance()
        if state is None:
            return 'drift', i, None


def report(tasks, rows, mass, steps):
    outcomes = Counter()
    first = Counter()
    unexcluded = []
    for pair in read_hits(tasks, rows, mass):
        if pair.last:
            raise ValueError('unexpected terminal')
        # The deterministic cursor history selects exactly one pair of prefixes.
        arms = [replay(pair.middle, b, steps) for b in (False, True)]
        outcomes.update(reason for reason, _, _ in arms)
        rejected = [n for reason, n, _ in arms if reason in ('drift', 'locked')]
        if rejected:
            first[min(rejected)] += 1
        else:
            unexcluded.append((sweep(0, pair.middle), arms))
    return dict(sorted(outcomes.items())), dict(sorted(first.items())), unexcluded


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--mass', type=int, default=20)
    parser.add_argument('--steps', type=int, default=20)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--jobs', action='store_true')
    mode.add_argument('--runner', type=Path)
    mode.add_argument('--results', type=Path)
    args = parser.parse_args()
    if not 0 <= args.mass <= 26 or args.steps < 1:
        parser.error('expected mass 0..26 and positive replay length')
    tasks = {job.name: job for job in jobs()}
    commands = ''.join(job.command()+'\n' for job in tasks.values())
    if args.jobs:
        print(commands, end='')
        return
    if args.runner:
        with subprocess.Popen([str(args.runner.resolve()), str(args.mass)], text=True,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            proc.stdin.write(commands)
            proc.stdin.close()
            outcomes, first, remaining = report(tasks, proc.stdout, args.mass, args.steps)
            if proc.wait():
                raise RuntimeError('native search failed')
    else:
        with args.results.open() as lines:
            outcomes, first, remaining = report(tasks, lines, args.mass, args.steps)
    print(f'jobs {len(tasks)}   controls {sum(first.values())+len(remaining)}')
    print('arms', outcomes)
    print('first rejection', first)
    print('unexcluded', len(remaining))
    for result in remaining:
        print(result)


if __name__ == '__main__':
    main()
