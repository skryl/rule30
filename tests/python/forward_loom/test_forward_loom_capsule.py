import unittest

from research.forward_loom.capsule.forward_loom_capsule import (
    BAND, Result, SEED, check_gate, contact_age, evolve, install, probes, replay, source,
)


class TestCapsule(unittest.TestCase):
    def test_seed(self):
        self.assertEqual(SEED.bit_length(), 6264)
        self.assertEqual(install(0, 0) ^ SEED, 1 << 6259)
        self.assertEqual(probes(), (6260, 6253, 6248, 6238))
        self.assertEqual(evolve(SEED, 1) >> 6262, 3)
        self.assertEqual(contact_age(), 866)
        self.assertEqual(source(1), (866, "11"))
        self.assertEqual(source(2)[1], "111")

    def test_positive(self):
        for n in (0, 1):
            self.assertEqual(replay(n), Result(866, "111111", True, 23256+1677*n))

    def test_zero(self):
        self.assertEqual(replay(bit=0), Result(None, "000100", False, None))

    def test_table(self):
        for word in range(3):
            self.assertEqual(replay(table=word), Result(None, "001010", False, None))

    def test_gate(self):
        check_gate()
        for word in (31, 62):
            self.assertIsNone(replay(contact=word).first_break)

    def test_pair(self):
        for word in BAND:
            self.assertEqual(replay(pair=word).first_break, 23256 if word == "11" else None)


if __name__ == "__main__":
    unittest.main()
