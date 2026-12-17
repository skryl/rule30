import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.quick_stop.tripwire.quick_stop_tripwire import ENTRANCE, ORIGIN, closure, lean, replay, target, tape


class TripwireTests(unittest.TestCase):
    def test_table(self):
        table = closure()
        self.assertEqual([len(a[0][1]) for a, _ in table.values()], [2, 114, 50, 27, 26, 15])
        self.assertEqual({target(z) for a, _ in table.values() for z in a[0][1] if tape(z) == "1"},
                         {"11", "10", "0"})
        text = io.StringIO()
        with redirect_stdout(text):
            lean()
        path = Path(__file__).resolve().parents[1] / "Rule30/QuickStopTripwireTable.lean"
        self.assertEqual(text.getvalue(), path.read_text())

    def test_raw(self):
        self.assertEqual(ORIGIN % (1 << 31), ENTRANCE)
        self.assertEqual(replay(), ("100", 1, 42, 924, 957, 978))

    def test_controls(self):
        for i in range(8):
            word = f"{i:03b}"
            self.assertEqual(replay(word).alarm, 978 if i == 4 else 1066)
            for b in (0, 1):
                high = (42, 924, 957, 978)
                low = (46, 1012, 1045, 1066)
                self.assertEqual(replay(word, b), (word, b, *(high if b else low)))
                self.assertEqual(replay(word, late=b)[2:], high if b else low)

    def test_multiple_edits(self):
        for i in range(8):
            for u in (0, 1):
                for v in (0, 1):
                    actual = replay(f"{i:03b}", u, late=v)
                    expected = 1110 if (i, u, v) == (7, 1, 0) else 978 if v else 1066
                    self.assertEqual(actual.alarm, expected)

    def test_invalid(self):
        for a, b in (("1", None), ("0a1", 1), ("100", 7)):
            with self.assertRaises(ValueError):
                replay(a, b)


if __name__ == "__main__":
    unittest.main()
