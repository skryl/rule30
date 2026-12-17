import os
import unittest

from research.track.canvas.track_canvas import (
    PHASE, Y_CODE, contact_check, encode, gates, grammar, pass_once, replay, seed, verify,
)


class CanvasTests(unittest.TestCase):
    def test_two_programs(self):
        for payload in ("00", "01"):
            verify(payload)
        self.assertEqual(gates("00")[0], gates("01")[0])
        self.assertNotEqual(gates("00")[1], gates("01")[1])

    def test_source_cost_and_carry(self):
        costs = {
            "00": ((280, 8), (328, 10), (328, 10), (376, 10)),
            "01": ((280, 8), (336, 10), (376, 12), None),
        }
        for p, cases in costs.items():
            book = grammar(p)
            for w, expected in zip(("00", "01", "10", "11"), cases, strict=True):
                with self.subTest(payload=p, bits=w):
                    q = (0, encode(seed(w)))
                    elapsed = 0
                    for n in range(13):
                        if n < 4:
                            i = (PHASE, Y_CODE)[n % 2][book[n % 2].index(q)]
                            pair = (PHASE.index(i) >> (n % 2)) & 3
                            self.assertEqual(pair, int(w[::-1], 2))
                        if not q[1]:
                            self.assertEqual((elapsed, n), expected)
                            break
                        if n == 2:
                            self.assertEqual(q, (4, encode("0"+w[0]+"0"+w[1])))
                            self.assertEqual(elapsed, 140)
                        if expected is None and n % 2 == 0 and n >= 2:
                            self.assertEqual(elapsed, 140+96*(n//2-1))
                            self.assertEqual(q, (4, encode("0101")))
                        elapsed += len(q[1])
                        q = pass_once(p, q)
                    else:
                        self.assertIsNone(expected)

    def test_170_tick_landing(self):
        for bits, shell in (("00", 6), ("10", 3), ("01", 0), ("11", 7)):
            self.assertEqual(contact_check(bits), shell)

    def test_invalid(self):
        for bits in ("", "1", "111", "a0"):
            with self.assertRaises(ValueError):
                contact_check(bits)
        with self.assertRaises(ValueError):
            grammar("10")

    @unittest.skipUnless(os.environ.get("CANVAS_FULL") == "1", "multi-million-tick replay")
    def test_ordinary_and_diagnostic_cones(self):
        for bits, register in ((None, 7), ("10", 5), ("01", 6), ("00", 4)):
            _, rows = replay("11", 4, replace=bits)
            self.assertEqual(rows[-1].register, register)
            self.assertEqual([len(r.tape) for r in rows], [56, 84, 32, 64, 32])
            self.assertFalse(any(r.alarm for r in rows))
            self.assertEqual(rows[-1].tick, 2171426)


if __name__ == "__main__":
    unittest.main()
