import unittest
from itertools import product

from research.quick_stop.cadence_memory.quick_stop_cadence_memory import MASKS, put, replay, verify_table


class RegisterTests(unittest.TestCase):
    def test_table(self):
        self.assertEqual(set(MASKS), set(map("".join, product("01H", repeat=2))))
        self.assertEqual(verify_table(), 522)
        for code in MASKS:
            for v in (0, (1 << 100)-1):
                self.assertEqual((put(v, code) ^ v) & ~(8191 << 21), 0)

    def test_transitions(self):
        for b, code in product(range(2), MASKS):
            expected = (b,) if code[b] == "H" else (b, int(code[b]))
            for backend in ("auto", "python"):
                t = replay([code, "01"], b, backend)
                self.assertEqual(t.reads, expected)
                self.assertEqual(t.alarm, 43 if code[b] == "H" else None)
        with self.assertRaises(ValueError):
            replay("invalid")

    def test_repeated_and_conditional(self):
        for b in range(2):
            for tail in ("0", "1", "11010"):
                t = replay(["10"]*80, b, tail=tail)
                self.assertEqual(t.edits, ())
                self.assertEqual(t.reads, (b, 1-b)*40)
                self.assertIsNone(t.alarm)
                commands = ["01"]*40 + ["1H"] + list(MASKS)*3
                a = replay(commands, b, "python", tail)
                fast = replay(commands, b, "auto", tail)
                self.assertEqual(a.clock, fast.clock)
                self.assertEqual(a.reads, fast.reads)
                self.assertEqual(a.edits, fast.edits)
                self.assertEqual(a.alarm, 483 if b else 560)
                self.assertTrue(any(t > a.alarm for t, _ in a.edits))
                self.assertTrue(all(t % 11 == 10 and 22 <= i <= 34 for t, i in a.edits))

    def test_unconditional_writes(self):
        commands = ["00", "11", "01", "10"]*30
        a = replay(commands)
        self.assertIsNone(a.alarm)
        self.assertEqual(a.reads, (0, 0, 1, 1)*30)
        self.assertEqual(replay().alarm, 98)
