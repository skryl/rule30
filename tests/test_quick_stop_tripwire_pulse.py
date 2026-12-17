import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.quick_stop.tripwire_pulse.quick_stop_tripwire_pulse import MASK, PULSE, all_ticks, arrival, graph, lean, send


class TripwirePulseTests(unittest.TestCase):
    def test_table(self):
        raw, fired, _, _, dead = graph()
        live = set()
        for t in range(22):
            words = set(raw[t][1]) - set(dead[t][1])
            self.assertTrue(words)
            self.assertTrue(set(map(send, words)) <= set(fired[t][1]))
            live.update(z & MASK for z in words)
        self.assertEqual(live, {i << 27 for i in range(16)} - {PULSE})
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        path = Path(__file__).resolve().parents[1] / "Rule30/QuickStopTripwirePulseTable.lean"
        self.assertEqual(out.getvalue(), path.read_text())

    def test_arrival(self):
        self.assertEqual(arrival(), (904, 978))
        for word in range(8):
            self.assertEqual(arrival(word)[1], 978 if word == 4 else 1066)
            self.assertEqual(arrival(word, 1), (904, 978))
            first, alarm = arrival(word, 0)
            self.assertTrue(first is None or first > 904)
            self.assertEqual(alarm, 1066)

    def test_all_ticks(self):
        self.assertEqual(all_ticks(), {65: 1715, 76: 2058, 87: 690, 98: 3083})


if __name__ == "__main__":
    unittest.main()
