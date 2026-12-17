"""Moving-ray brackets on three phase-based Rule 30 encodings."""

import argparse
from dataclasses import dataclass

from research.compass_bell.overview import compass_bell as bell
from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head.pilot.watch_head_pilot import seed


@dataclass(frozen=True)
class Trial:
    layout: str
    table: Program
    mark: int | None
    words: tuple[str, str, str]
    gap: int
    packed: bool = False

    def age(self, word):
        if self.layout == "Queue":
            step = Board(0, queue.header(self.table)).P
            return step*queue.launch(0, word)+1
        if self.layout == "Ring":
            return 32*ring.launch(0, word)+1
        p = bell.Target(self.table, self.mark)
        payload = bell.encode_program(p) if self.packed else 0
        return 32*bell.launch(p, payload, 0, word)+1

    def hit(self, word):
        seen = set()
        for phase, w in self.table.states(word, 20):
            if self.mark == phase and w.startswith("1"):
                return True
            if not w:
                return self.mark is None
            if (phase, w) in seen:
                return False
            seen.add((phase, w))
        raise AssertionError("no source certificate")

    def check(self):
        if tuple(map(self.hit, self.words)) != (False, True, False):
            raise AssertionError("invalid source witnesses")
        left, center, right = map(self.age, self.words)
        a, b = center-left, right-center
        if min(a, b) <= 0 or a+b != self.gap or a % 64 or b % 64:
            raise AssertionError((a, b))
        return a, b

    def row(self, word, backend):
        if self.layout == "Queue":
            return queue.encode(self.table, word, backend)
        strobe = (self.age(word)-1)//32
        # The packed example exceeds two billion preparation ticks.
        # Project just the observed suffix using its proved 832-tick return.
        return seed(strobe % 26 if self.packed else strobe, backend)


TRIALS = (
    Trial("Queue", Program(("1",)), None, ("1", "00", "10"), 2048),
    Trial("Ring", ring.PILOT, 2, ("00", "10", "01"), 832),
    Trial("Bell two", Program(("", "")), 0, ("", "1", "0"), 25920),
    Trial("Bell four", Program(("1", "", "", "")), 1, ("", "1", "0"), 26112),
    Trial("Bell packed", Program(("", "")), 0, ("00", "11", "01"), 45760, True),
)


def uncovered(a, b, p, q):
    """Ticks in the first cycle without either equal-age witness."""
    if min(a, b, p, q) <= 0:
        raise ValueError("need positive parameters")
    return [t for t in range(p)
            if (t+a)*q//p != t*q//p and (t < b or (t-b)*q//p != t*q//p)]


def replay(trial, backend="auto"):
    a, b = trial.check()
    p = trial.gap
    # Sample both sides of each change of witness on two successive levels.
    requests = [[], [], []]
    checks = []
    for k in (0, 1):
        for r in sorted({0, 1, b-2, b-1, b, b+1, p-2, p-1}):
            t = k*p+r
            side, u = (0, t+a) if r < b else (2, t-b)
            if u//p != k or u % 64 != t % 64:
                raise AssertionError((k, t, u))
            for delay in range(6):
                key = len(checks)
                # Read the same absolute sites on every row of each movie.
                for idx, age in ((1, t), (side, u)):
                    if trial.packed and -k-delay < -14:
                        raise AssertionError("outside proved projection")
                    requests[idx].append((age+delay, age-k, 22, key))
                checks.append([])
    for word, batch in zip(trial.words, requests, strict=True):
        batch.sort()
        used, values = sample(trial.row(word, backend), [item[:3] for item in batch], backend)
        for item, v in zip(batch, values, strict=True):
            checks[item[-1]].append(v)
    if any(len(v) != 2 or v[0] != v[1] for v in checks):
        raise AssertionError(trial.layout)
    return used, len(checks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for case in TRIALS:
        name, count = replay(case, args.backend)
        print(case.layout, name, "ages", *map(case.age, case.words),
              "gap", case.gap, "matching rows", count)
