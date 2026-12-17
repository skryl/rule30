import unittest
from itertools import product

from research.general.clocks import clock4
from research.general.clocks import phase_latch as latch
from research.general.channel.channel import observe
from research.general.rule30.rule30 import Row


class TestClocks(unittest.TestCase):
    def test_certificates(self):
        latch.verify()
        clock4.verify()

    def test_signed_delay(self):
        for n in range(3):
            for commands in product(latch.OPS, repeat=n):
                for b, right in product((0, 1), ("0", "11010")):
                    self.assertEqual(latch.replay(commands, b, right), latch.reference(commands, b))

    def test_cascade(self):
        programs = (["flip", "add_if_odd"], [], list(latch.OPS), ["clear", "add_if_even"])
        for b in (0, 1):
            events = list(latch.trace(programs, b, "101110"))
            self.assertEqual(len(events), 2*len(programs)+sum(map(len, programs)))
            self.assertEqual(events[-1]["bit"], 0)
            for event in events:
                self.assertIn(event["raw"], latch.CLOCK+latch.REG)

    def test_permanent_parity_switch(self):
        for flip in (None, 0, 1):
            rows = list(latch.loop(4, flip, "01011"))
            for i, sample in enumerate(rows):
                self.assertEqual(sample["bit"], int(flip is not None and i > 2*flip))
                self.assertEqual(sample["tick"], 780+3072*(i//2)+504*(i%2))
                self.assertEqual(sample["site"], -354-1448*(i//2)-256*(i%2))

    def test_mod_four(self):
        for q, n in product(range(4), range(9)):
            program = [(n+2, True), (0, False), (2, True)]
            rows = list(clock4.replay(q, program, "01110100"))
            answer = int((q+n)%4 == 0)
            self.assertEqual(rows[n+2], dict(tick=12*n+936, site=-8*n-286, action="read", value=answer))
            self.assertEqual(rows[n+3]["tick"], 12*n+936+804+24*answer)
            self.assertEqual(rows[n+3]["value"], 1+answer)
            self.assertEqual(rows[-1]["value"], 2-answer)

    def test_bidirectional_switch(self):
        for b, flip in product((0, 1), (None, 0, 1)):
            events = list(clock4.loop(b, 4, flip, "11100"))
            for i, sample in enumerate(events):
                self.assertEqual(sample["bit"], b ^ int(flip is not None and i > 2*flip))
                self.assertEqual(sample["tick"], 1776*(i//2)+912*(i%2))
                self.assertEqual(sample["site"], 124-810*(i//2)-386*(i%2))

    def test_diagnostic_physics(self):
        seed = Row("010010111010", -4, "01101", "101")
        windows = [(t, -7, 15) for t in range(15)]
        t, site = 5, 1
        reference = list(seed.cone(-7, 7, 14))
        patch = list(seed.cone(-16, 16, t))[-1]
        patch = list(patch)
        patch[site+16] ^= 1
        after = Row("".join(map(str, patch)), -16)
        reference[t+1:] = list(after.cone(-7, 7, 14-t))[1:]
        self.assertEqual(list(observe(seed, iter(windows), (t, site))),
                         ["".join(map(str, r)) for r in reference])


if __name__ == "__main__":
    unittest.main()
