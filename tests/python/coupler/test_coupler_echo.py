import unittest
from itertools import product

from research.coupler.echo.coupler_echo import WORD, mounted, observe, reports
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import plate


class TestEcho(unittest.TestCase):
    def test_monitor(self):
        self.assertEqual(WORD, "1000001101101011010000100001011011000")
        self.assertEqual(observe(WORD), 36)
        for gap in range(20, 46):
            x = "0"*42 + "1000" + "1"*(gap-4) + "1000"
            self.assertEqual(observe(x), 78 if gap == 33 else None)
        for middle in ("0"*29, "1"*29, ("010"*10)[:29]):
            self.assertEqual(observe("1000"+middle+"1000"), 36)

    def test_echo_gate(self):
        for k in (9, 13):
            for a, b in product(range(2), repeat=2):
                row = mounted(k, a, b)
                _, taps = sample(row, [(0, 31, 1), (0, 29, 1), (2, 29, 1)])
                self.assertEqual(list(map(int, taps)), [a, 1-b, 1-a*b])
                expected = None if a and b else 108
                for backend in ("auto", "python"):
                    self.assertEqual(reports(row, 268, backend)[1:], (expected, expected))

    def test_generated(self):
        for k in (3, 6, 9):
            for bit in (0, 1):
                _, row = plate(k, bit)
                expected = None if bit else 106
                for backend in ("auto", "python"):
                    self.assertEqual(reports(row, 268, backend)[1:], (expected, expected))

    def test_output_wire(self):
        # Hold the top pin high, then invert the computed wire alone.
        for b in (0, 1):
            row = mounted(9, 1, b)
            for backend in ("auto", "python"):
                expected = 108 if b else None
                self.assertEqual(reports(row, 268, backend, flip=(2, 29))[1:],
                                 (expected, expected))

    def test_common_veto(self):
        # Clamping the carried wire to zero leaves the quiet row alone.
        for a, b in product(range(2), repeat=2):
            row = mounted(9, a, b)
            for backend in ("auto", "python"):
                _, (head,) = sample(row, [(43, 1, 12)], backend)
                self.assertEqual(int(head[::-1], 2), 0xF1C if a and b else 0x59C)
                flip = None if a and b else (43, 8)
                self.assertEqual(reports(row, 268, backend, flip=flip)[1:],
                                 (None, None))
