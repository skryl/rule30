"""Replay the 386-symbol X/Y circuit with XOR-by-exhaustion."""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, P, Y
from research.forward_loom_bobbin.circuit.forward_loom_bobbin_circuit import INPUTS, Report, choices
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, scan

SUFFIX = '202341100312110143'


def tape(x, y):
    return load(choices(x, y, SUFFIX))


class Outcome(NamedTuple):
    reports: tuple[Report, ...]
    edit: tuple[int, int] | None
    time: int
    remaining: str

    @property
    def empty(self):
        return self.remaining == ''


def replay(x, y, erase=False):
    """Execute each ordinary command. Optionally erase one NAND daughter high."""
    word = tape(x, y)
    queue = deque(word)
    reports = []
    edit = None
    t = 0
    for generation in range(41):
        word = ''.join(queue)
        q, ones = scan(t, word)
        if not word or (q == 4 and ones and 3 not in ones):
            return Outcome(tuple(reports), edit, t, word)
        for i in range(len(queue)):
            bit = queue.popleft()
            app = TABLE[t % 5] if bit == '1' else ''
            if i == 0 and generation in (4, 6, 8):
                reports.append(Report(t, t % 5, bit, app))
                if erase and generation == 8:
                    edit = t+1, len(queue)+app.index('1')
                    app = app.replace('1', '0', 1)
            queue.extend(app)
            t += 1
    raise AssertionError("no terminal certificate")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--erase', action='store_true')
    args = parser.parse_args()
    for x, y in INPUTS:
        out = replay(x, y, args.erase)
        actual = tuple(r.appendant for r in out.reports)
        if actual != tuple((P, Y)[b] for b in (x, y, 1-x*y)):
            raise AssertionError("generated record")
        if out.empty != (x != y and not args.erase):
            raise AssertionError("exhaustion")
        print(x, y, [(r.command, r.appendant) for r in out.reports])
        if out.edit:
            print('  cleared at', out.edit)
        print('  empty at' if out.empty else '  permanent survival from', out.time)


if __name__ == '__main__':
    main()
