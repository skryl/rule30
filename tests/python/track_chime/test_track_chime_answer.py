import unittest
from itertools import product

from research.track_chime.answer.track_chime_answer import array, logical, replay, tape, xor_test


class AnswerTests(unittest.TestCase):
    def test_array(self):
        for v in product("01", repeat=4):
            stream = array("".join(v))
            self.assertEqual(logical(stream), "1" in v)
            for edit in (False, True):
                _, gates, result = replay(stream, edit)
                self.assertEqual(gates, "00001")
                self.assertEqual(result[0], "slow" if ("1" in v) ^ edit else "fast")

    def test_xor(self):
        for a, b, stamp in (("0", "0", 2534), ("0", "1", 834), ("1", "0", 820), ("1", "1", 659)):
            s = xor_test(0, a, b)
            self.assertEqual(logical(s), a != b)
            self.assertEqual(replay(s)[2], ("slow" if a != b else "fast", stamp))
            self.assertEqual(replay(s, True)[2][0], "fast" if a != b else "slow")

    def test_single_cell(self):
        z = tape(array("0000"))
        for i in range(4):
            y = tape(array("0"*i+"1"+"0"*(3-i)))
            self.assertEqual((z.width, z.later), (y.width, y.later))
            self.assertEqual([28+k for k, (a, b) in enumerate(zip(z.prefix, y.prefix)) if a != b],
                             [194+548*i])

    def test_not_general(self):
        self.assertIsNone(replay(["00"])[2])
        self.assertFalse(logical(["10", "01"]))
        self.assertEqual(replay(["10", "01"])[2][0], "slow")

    def test_signed_total(self):
        for s in product(("00", "01", "10", "11"), repeat=3):
            self.assertEqual(logical(s), s.count("10") != s.count("01"))


if __name__ == "__main__":
    unittest.main()
