import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo as echo
from research.general.orbits.orbits import EXE


class EchoTest(unittest.TestCase):
    def test_repeated_decrement_and_underflow(self):
        engine, stages = echo.replay(6)
        self.assertEqual(len(stages), 13)
        for j, stage in enumerate(stages):
            self.assertEqual((stage.tick, stage.site), (220+456*j, -92-176*j))
            self.assertEqual(stage.before, 12-j)
            self.assertEqual(stage.after, max(0, 11-j))
            self.assertEqual((stage.marker, stage.high), (int(j < 12),)*2)
            if j < 12:
                self.assertEqual(stage.suffix, echo.STOCK[278:310])
        self.assertEqual(stages[-1].suffix, "11011010100000101010010000111100")
        if EXE.is_file():
            self.assertNotEqual(engine, "python")

    def test_common_stock_and_input_boundary(self):
        a, b = echo.install(0), echo.install(45)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.right, b.right)
        self.assertEqual(len(a.left), 632)
        self.assertEqual(len(a.right), 20)
        self.assertEqual(a.start, -35)
        self.assertEqual(b.start, -35)
        self.assertEqual(len(b.data)-len(a.data), 6080)

    def test_reference_and_zero(self):
        self.assertEqual(echo.replay(0)[1][0].high, 0)
        engine, values = echo.replay(1, backend="python")
        self.assertEqual(engine, "python")
        self.assertEqual(values, echo.replay(1)[1])

    def test_negative(self):
        with self.assertRaises(ValueError):
            echo.install(-1)


if __name__ == "__main__":
    unittest.main()
