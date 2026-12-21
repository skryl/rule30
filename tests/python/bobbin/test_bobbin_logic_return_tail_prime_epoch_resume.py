import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_resume as resume


class EpochResumeTest(unittest.TestCase):
    def test_open_ends_and_actions(self):
        resume.verify()

    def test_literal_board_and_intervention(self):
        weights = (1, 2, 4, 8)
        seen = set()
        for value in range(16):
            _, direct = resume.replay(weights, value)
            _, changed = resume.replay(weights, value, diagnostic=True)
            self.assertEqual(direct.released, changed.released)
            self.assertNotEqual(direct.updated & 15, changed.updated & 15)
            self.assertEqual(direct.tick, 3427+24*(value//2))
            self.assertEqual(direct.changed != changed.changed, 4 <= value < 12)
            seen.add(direct.updated & 15)
        self.assertEqual(seen, set(range(16)))

    def test_higher_classes(self):
        inputs = [resume.replay((1, 2, 4, 8, 16, 32), n, 8)[1] for n in range(64)]
        for size, period in [(4, 16), (6, 32), (8, 64)]:
            for field in ("released", "updated", "ready"):
                low = [getattr(report, field) & ((1 << size)-1) for report in inputs]
                self.assertEqual(len(set(low)), period)
                self.assertTrue(all(bit == low[i % period] for i, bit in enumerate(low)))

    def test_arbitrary_suffix_and_backend(self):
        for weights, value in [((), 0), ((3, 2, 0), 7), ((13, 5, 21), 6)]:
            args = (weights, value, 13, 0x1f90)
            self.assertEqual(resume.replay(*args)[1],
                             resume.replay(*args, backend="python")[1])

    def test_invalid_register(self):
        for width, seed in [(4, 0), (5, 8), (5, 32), (5, -1)]:
            with self.assertRaises(ValueError):
                resume.payload(width, seed)
