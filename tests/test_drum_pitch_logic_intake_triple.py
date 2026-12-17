import unittest

from research.drum.pitch_logic_intake_triple.drum_pitch_logic_intake_triple import CHOOSE, EDGE, PREFIX, ROUTE, WIDTH, install, replay, truth_tables
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card
from research.general.orbits.orbits import EXE


class TripleIntakeTests(unittest.TestCase):
    def test_only_three_initial_sites(self):
        self.assertEqual((len(ROUTE), len(PREFIX), WIDTH), (468, 990, 6950))
        rows = [install((CHOOSE,), u) for u in range(8)]
        for u, x in enumerate(rows):
            self.assertEqual(x.start, rows[0].start)
            self.assertEqual(x.start+len(x.data), 6943)
            want = [j for j, bit in zip((15, 54, 92), f"{u:03b}") if bit == "1"]
            self.assertEqual([i for i in range(x.start, 6943) if x[i] != rows[0][i]], want)

    def test_three_independent_receipts(self):
        wakes = []
        for u in range(8):
            a, c, d = map(int, f"{u:03b}")
            with self.subTest(u=u):
                _, events, result, wake = replay((CHOOSE,), u)
                self.assertEqual([(e.incoming, e.phase) for e in events],
                                 [(a, 0), (c, a), (d, a ^ c)])
                self.assertEqual(result, a ^ c ^ d)
                wakes.append(wake)
        for i, edge in enumerate(EDGE):
            x, y = wakes[2*i:2*i+2]
            self.assertEqual(x[:edge], y[:edge])
            self.assertNotEqual(x[edge], y[edge])

    def test_stop_without_toggle_and_rearm(self):
        program = (Card("stop", False, 2), CHOOSE)
        for u in range(8):
            a, c, d = map(int, f"{u:03b}")
            _, events, result, _ = replay(program, u, right="11001")
            self.assertEqual(events[2].reports, "100000000" if d and a == c else "000000000")
            self.assertEqual((events[3].incoming, events[3].phase), (0, a ^ c))
            self.assertEqual(result, a ^ c)

    def test_three_input_truth_tables(self):
        _, times, sites = truth_tables()
        self.assertEqual((len(times), len(sites)), (851, 1023))
        self.assertEqual(set(times), set(range(256)))
        self.assertEqual(set(sites), set(range(256)))
        self.assertEqual((times[12], times[55], times[331]), (0x80, 0x96, 0xE8))
        self.assertEqual((sites[80], sites[135], sites[695]), (0x80, 0x96, 0xE8))
        self.assertEqual(truth_tables("python", "100101")[1:], (times, sites))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_and_reference(self):
        for u in range(8):
            x = replay((CHOOSE,), u, "scalar")
            y = replay((CHOOSE,), u, "python", "101101")
            self.assertEqual(x[1:], y[1:])

    def test_invalid_arguments(self):
        for u in (-1, 8):
            with self.assertRaises(ValueError):
                install((CHOOSE,), u)
        with self.assertRaises(ValueError):
            replay((), 0)


if __name__ == "__main__":
    unittest.main()
