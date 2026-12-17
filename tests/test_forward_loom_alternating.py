"""Check every joint tag and both outcomes at equal levels."""
from unittest import TestCase

from research.forward_loom.alternating.forward_loom_alternating import encode, replay, tape
from research.forward_loom.shutter.forward_loom_shutter import decode, source
from research.forward_loom.toggle.forward_loom_toggle import encode as wire


class TestForwardLoomAlternating(TestCase):
    def test_literal_program(self):
        for n in range(6):
            for m in range(6):
                data = tape(n, m)
                self.assertEqual(decode(data), (n, m))
                self.assertEqual(len(data), 6*4**n+3+18*4**m)
                won = n < m or (n == m and n%2 == 0)
                self.assertEqual(source(data, n+m+5), n+1 if won else None)

    def test_constant_launcher(self):
        self.assertEqual(encode(tape(1, 1)), wire("1010", 1, 1))
        with self.assertRaises(ValueError):
            tape(-1, 1)

    def test_contacts(self):
        for n, m, report in [(0, 0, 832), (1, 1, None), (2, 2, 1404),
                             (2, 1, None), (1, 2, 1118)]:
            r = replay(n, m)
            self.assertEqual(r.first_alarm, report)
            self.assertEqual(r.tags, "101"[:min(n, m)+1])
