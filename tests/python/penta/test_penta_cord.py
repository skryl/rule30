"""Replay the edited physical cone independently of the symbolic five-rule update."""
import subprocess
import unittest

from research.general.orbits.orbits import EXE
from research.penta.cord.penta_cord import Stage, plan, replay, wired


def oracle(payload, tape, rounds):
    phase, result = 0, []
    for _ in range(rounds):
        children = []
        for digit in tape:
            children.extend(str(phase) if digit == i else "-" for i in range(3))
            children.extend(str((phase+r) % 5) if digit == 4 else "-" for r in payload)
            phase = (phase + (2 if digit == 1 else int(digit == 3))) % 5
        tape = [None if r == "-" else int(r) for r in children]
        result.append(Stage("".join(children), phase, all(r is None for r in tape)))
    return result


class CordTest(unittest.TestCase):
    def test_uniform_geometry(self):
        for payload, n, rounds in [([], 0, 3), ([3], 1, 4), ([0, 4, 1], 5, 2)]:
            schedule, outputs = plan(payload, n, rounds)
            seen = set()
            last, limit = 0, 2
            total = 0
            for slots, _, _, _ in outputs:
                total += (139+41*len(payload))*n
                n *= 3+len(payload)
                self.assertEqual(len(slots), n)
                total += 58+15*n
            self.assertEqual(total, schedule.block)
            for t, x, size, *args in schedule.events:
                self.assertGreaterEqual(t, last)
                last = t
                if size:
                    self.assertFalse(args)
                    limit += size
                else:
                    turn, offset = divmod(t, 39)
                    self.assertIn(offset, (0, 8))
                    self.assertEqual(x, -18*turn-1)
                    self.assertNotIn(turn, seen)
                    seen.add(turn)
                    self.assertTrue(0 <= args[0] < limit)
            self.assertEqual(limit, schedule.count)

    def test_fallback(self):
        for payload, tape in [([], []), ([], [1]), ([3], [4])]:
            _, states = replay(payload, tape, 1, "python")
            self.assertEqual(states, oracle(payload, tape, 1))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_feedback(self):
        for p, a, count in [([3], [4], 3), ([4], [4], 3), ([], [1, 2, 3], 2),
                            ([1, 2], [0, 1, 2, 3, 4], 2), ([], [3], 2)]:
            with self.subTest(p=p, a=a):
                _, states = replay(p, a, count)
                self.assertEqual(states, oracle(p, a, count))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_distant_copy_and_rejection(self):
        events = [(0, 0, 1), (1, 795, 0, 2), (1, 795, 1), (2, 790, 10),
                  (3, 778, 0, 0), (4, 765, 0, 1), (5, 750, 50)]
        row = "1"+"0"*810
        self.assertEqual(wired(row, events)[1], wired(row, events, "python")[1])
        for event in [(0, 2, 0, 2), (0, 2, 0, -1), (0, 811, 0, 0), (1, 0, 0)]:
            with self.assertRaises(subprocess.CalledProcessError):
                wired(row, [event])
