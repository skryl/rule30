import unittest

from research.watch_head_canal.unison_phase import watch_head_canal_unison_phase as phase


class PhaseTests(unittest.TestCase):
    def test_examples(self):
        for m in phase.EXAMPLES:
            self.assertEqual(phase.replay(m) % m, 0)

    def test_joint_phase(self):
        d = phase.replay(143)
        self.assertEqual(d, 33056565380087516467200)
        self.assertEqual((d % 11, d % 13), (0, 0))
        a, b, *_ = phase.EXAMPLES[143]
        self.assertEqual(a.count("1"), b.count("1"))
        x, y = [phase.PERIOD*phase.age(0, phase.load(bits)) for bits in (a, b)]
        for t in (0, 1, 10**60):
            self.assertEqual(x+t, y+d+t)


if __name__ == "__main__":
    unittest.main()
