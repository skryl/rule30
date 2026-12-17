import unittest
from pathlib import Path

from research.coupler.triad.coupler_triad import GUARDS, guard_masks, replay
from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class TriadTests(unittest.TestCase):
    def test_guard(self):
        source = Path(__file__).resolve().parents[1]/"Rule30"/"CouplerTriadGuard.lean"
        actual = [int(line.split("=>")[1], 16) for line in source.read_text().splitlines()
                  if line.startswith("  | ") and "=> 0x" in line]
        self.assertEqual(actual, guard_masks())

    def test_seven_changes(self):
        for guard in GUARDS:
            for w in range(8):
                head = f"{w:03b}"
                result = replay(1, head+guard, 3, right="100110")[1:]
                expected = (None, None, None) if head == "001" else (0, 26, 330)
                self.assertEqual(result, expected)

    def test_late(self):
        self.assertEqual(replay(1, "001", 21)[1:], (None, None, None))
        self.assertEqual(replay(1, "001", 22)[1:], (22, 48, 572))
        self.assertEqual(replay(3, "001", 22)[1:], (22, 100, 1144))
        self.assertEqual(replay(1, "00101001", 3, backend="python")[1:], (2, 28, 352))

    def test_pair(self):
        a = 22
        left = "".join(bit(46-j) for j in range(143))
        for tail in ("", "10101", "0100100", "111100011"):
            row = Row("0001"+tail, a, left)
            _, trace = sample(row, [(t, 2, a+2) for t in range(150)])
            for k in range(9):
                lo = 11*k+10
                change = "0" in trace[lo][-1]+trace[lo+1][-1]
                self.assertEqual(trace[lo+8][-5] == "1", change)
                if change:
                    col = "".join(x[0] for x in trace)
                    self.assertEqual(col.find("010")+2, 11*k+56)
                    break
