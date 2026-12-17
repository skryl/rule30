"""A stationary every-tick detector for repeated four-state tests."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.quad.double_tape_quad import RAW, WIDTH, install, table, tape

IDENTITY = tuple(range(4))
REVERSE = IDENTITY[::-1]


@dataclass(frozen=True)
class Test:
    enabled: bool
    target: int
    action: tuple[int, ...]

    def __post_init__(self):
        object.__setattr__(self, "action", tuple(self.action))
        if self.target not in range(4) or len(self.action) != 4 or any(q not in range(4) for q in self.action):
            raise ValueError("invalid state or transition")


def triple(test):
    """Return a permutation, an enabled/disabled probe, and the recovery map."""
    arm = IDENTITY if test.enabled else REVERSE
    for k in (2, 3):
        perm = list(IDENTITY)
        perm[1], perm[k] = k, 1
        first = tuple(perm[(q-test.target) % 4] for q in range(4))
        total = tuple(arm[i] for i in first)
        if total != test.action:
            last = tuple(test.action[total.index(i)] for i in IDENTITY)
            assert first != IDENTITY != last
            return first, arm, last
    raise AssertionError("the two permutations are distinct")


def marked(action, flags):
    """Probe any subset of the four source labels, then apply action once."""
    return tuple(Test(bool(flags >> i & 1), i, action if i == 3 else IDENTITY) for i in IDENTITY)


def rising(action, bit):
    """Select transitions taking the observed bit from zero to one."""
    flags = sum(int(not bit(i) and bit(action[i])) << i for i in IDENTITY)
    return marked(action, flags)


@lru_cache(maxsize=4)
def signature(backend):
    return tape([table(IDENTITY)], backend)+"01"


def prepare(program, backend="auto"):
    """The extra nonidentity card covers the final detector cone."""
    cards = [table(f) for test in program for f in triple(test)]
    return tape(cards+[table(REVERSE)], backend)


def scan(row, through, pattern):
    """Check every stationary window in one exact cone. No phase filtering."""
    if row.start+through > -len(pattern) or row.right != "0":
        raise ValueError("not enough certified cone")
    value = int(row.data[::-1], 2)
    goal = int(pattern[::-1], 2)
    mask = (1 << len(pattern))-1
    index = -row.start-len(pattern)
    reports = []
    phases = []
    for t in range(through+1):
        if (value >> (index-t)) & mask == goal:
            reports.append(t)
        if t % 3330 == 0:
            word = value >> (-2-row.start-t)
            found = [q for q in IDENTITY if word % (1 << WIDTH[q]) == RAW[q]]
            if len(found) != 1:
                raise AssertionError((t, found))
            phases.extend(found)
        value ^= (value >> 1) | (value >> 2)
    return tuple(reports), tuple(phases)


def replay(program, s, backend="auto"):
    program = tuple(program)
    row = install(prepare(program, backend), s)
    alarms, phases = scan(row, 9990*len(program), signature(backend))
    q, expected, levels = s, [], [s]
    for i, test in enumerate(program):
        if test.enabled and q == test.target:
            expected.append(9990*i+3330)
        for f in triple(test):
            levels.append(f[levels[-1]])
        q = test.action[q]
        assert levels[-1] == q
    assert tuple(expected) == alarms and tuple(levels) == phases
    return alarms, phases[::3]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rounds", type=int, nargs="?", default=5)
    parser.add_argument("--state", type=int, choices=range(4), default=0)
    args = parser.parse_args()
    wheel = Test(True, 0, (1, 2, 3, 0))
    events, trace = replay([wheel]*args.rounds, args.state)
    print("States", trace)
    print("Detector ticks", events)
