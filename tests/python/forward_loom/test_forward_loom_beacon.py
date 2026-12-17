import unittest

from research.forward_loom.beacon.forward_loom_beacon import Result, cut, date, install, observe, samples, site, source, tile
from research.general.rule30.rule30 import Program


class Beacon(unittest.TestCase):
    def test_local_jobs(self):
        for word in ("000100001", "000001100", "001001001", "100000100"):
            x = install(word)
            jobs = list(samples(x, len(word)//3))
            self.assertEqual("".join(a for a, _ in jobs), word)
            end = "".join(b for _, b in jobs if b is not None)
            states = Program(("1", "01", "0")).states(word, len(word))
            self.assertEqual(list(states)[-1], (0, end))
            for j, (frame, _) in enumerate(jobs):
                width = cut(j+1)-cut(j)
                self.assertEqual((x >> cut(j)) % (1 << width), tile(j, frame))

    def test_generation_and_cycle(self):
        for k in range(5):
            tail = "100001001"*(3*k)
            for gap in (0, 2):
                start = "000"*gap
                for pair, out in (("100001", "10"), ("001100", "01")):
                    word = start+pair+tail
                    first, outcome, steps = source(word)
                    self.assertEqual(first, out+"100"*(3*k))
                    self.assertEqual(outcome, "empty" if out == "10" else "cycle")
                    if out == "10":
                        self.assertEqual(steps, len(word)+4+12*k)

    def test_later_job(self):
        t = date(1)
        x = install("000100001")
        self.assertEqual(observe(x, t-1), Result(None, None, None))
        self.assertEqual(observe(x, t), Result(t, t, t))
        self.assertEqual(observe(install("001100"), t), Result(None, None, None))

    def test_vetoes(self):
        x = install("100001")
        t = date(0)
        self.assertEqual(observe(x, t), Result(t, t, t))
        for tick, offset in ((0, 44), (1, 49), (98, 135)):
            self.assertEqual(observe(x, t, (tick, site(0)+offset)), Result(None, None, None))

    def test_low_branch(self):
        x = install("001100")
        for tick, offset in ((0, 44), (6, 43), (6, 42), (0, 20)):
            t = (90 if offset == 20 else 116)+1677*3
            self.assertEqual(observe(x, t, (tick, site(0)+offset)), Result(t, t, t))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install("010")
        with self.assertRaises(ValueError):
            install("00100")
        with self.assertRaises(ValueError):
            observe(0, 12, (13, 20))


if __name__ == "__main__":
    unittest.main()
