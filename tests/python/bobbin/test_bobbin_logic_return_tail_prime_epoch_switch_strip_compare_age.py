"""Native replay and independent packed arithmetic for the age reader."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_age as age


class StripCompareAgeTest(TestCase):
    def test_silence(self):
        for s in (0, 1):
            for timer in (False, True):
                self.assertEqual(age.source(s, timer).data[:9], f"{400+s:09b}")
                self.assertIsNone(age.replay(s, 0, timer, quiet_ticks=768)[1])

    def test_age_and_gate(self):
        for s in (0, 1):
            for timer in (False, True):
                for n in (*range(1, 15), 43, 257, 1024):
                    _, j, inputs, outputs = age.replay(s, n, timer)
                    self.assertLessEqual(j, 7+2*n)
                    b, d, r, h = map(int, inputs)
                    self.assertEqual(outputs, f"{b ^ (d | r)}{d ^ (r | h)}")

    def test_doubling_and_odd_multiples(self):
        for s in (0, 1):
            ranks = [age.replay(s, 2**k)[1] for k in range(13)]
            self.assertEqual(ranks, sorted(set(ranks)))
            self.assertEqual(ranks[:7], [v+4*(1-s) for v in (0, 2, 3, 5, 6, 8, 14)])
            for k, j in enumerate(ranks[:8]):
                for m in (3, 7, 11):
                    self.assertEqual(age.replay(s, 2**k*m)[1], j)

    def test_independent_scalar(self):
        for s in (0, 1):
            self.assertEqual(age.replay(s, 37, True, "python")[1:], age.replay(s, 37, True)[1:])
