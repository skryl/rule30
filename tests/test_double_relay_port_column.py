"""All consecutive samples matter, including the setup and splice boundaries."""
import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.port.double_relay_port import ACTION, PERIOD, SETUP, SOURCE, STATES, WORDS, install
from research.double_relay.port_column.double_relay_port_column import different, observe, trial
from research.double_tape_pent.column.double_tape_pent_column import certificate, changes
from research.general.orbits.orbits import EXE


class CheckedCommands(unittest.TestCase):
    def test_integers(self):
        # Reconstruct the compact startup certificates checked in Lean.
        root = Path(__file__).resolve().parents[1] / "Rule30"
        for suffix, rows in (("Code", ACTION), ("Launch", (SETUP,))):
            parts = [certificate(row) for row in rows]
            self.assertTrue(all(starts == () for _, _, starts in parts))
            source = (root / f"DoubleRelayPortColumn{suffix}.lean").read_text()
            got = [int(word, 16) for word in re.findall(r"0x[0-9a-f]+", source)]
            self.assertEqual(got, [a for a, _, _ in parts] + [b for _, b, _ in parts])

    def test_limits(self):
        for k in (-1, 1):
            with self.assertRaises(ValueError):
                trial(1, cycle=k)
        with self.assertRaises(ValueError):
            trial(4, bit=1, cycle=0)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_direct(self):
        base, stop = (install(7, q, 1) for q in (1, 2))
        x, y = base.row, stop.row
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                          if a != b], [7, 9, 18, 19])
        a, b = map(observe, (base, stop))
        self.assertEqual(len(a.bits), 7*PERIOD)
        self.assertEqual(changes(a.bits, 3), [])
        self.assertEqual(a.alarms(), [])
        self.assertEqual(b.alarms(), list(range(7826, 7*PERIOD, PERIOD)))
        self.assertEqual(different(a, b), list(range(7819, 7*PERIOD, PERIOD)))

    def test_full_domain(self):
        for p, states in enumerate(STATES):
            for q in states:
                with self.subTest(rotation=p, q=q):
                    data = observe(install(4, q, p))
                    # An empty queue continues to emit on every following pass.
                    after = list(SOURCE.states(WORDS[q], 4, p))[1:]
                    empty = [not w for _, w in after] + [True]*(4-len(after))
                    self.assertEqual(data.zeros(), empty)
                    self.assertEqual(data.alarms(), [PERIOD*i+1260 for i, e in enumerate(empty) if e])

    def test_seed_and_generated_bit(self):
        for k in (0, 1, 2):
            n = 6*k+5
            live = trial(n)
            alt = trial(n, cycle=k)
            self.assertEqual(live.alarms(), [])
            self.assertEqual(changes(live.bits[PERIOD:], 3), [])
            self.assertEqual(different(live, alt), [39396*k+14385+PERIOD*i for i in range(3)])
            self.assertEqual(alt.alarms(), [39396*k+14392+PERIOD*i for i in range(3)])
            if k == 0:
                self.assertEqual(trial(n, 1), alt)


if __name__ == "__main__":
    unittest.main()
