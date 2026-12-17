import random
import unittest

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import Machine, instructions, track
from research.double_relay.bobbin_weave_queue.double_relay_bobbin_weave_queue import choices, leading, paired
from research.general.rule30.rule30 import words


class QueueTests(unittest.TestCase):
    def test_produced_and_reread(self):
        rng = random.Random(3587)
        samples = tuple(words(4))
        for mask in range(16):
            table = [rng.choice(samples) for _ in range(8)]
            m = Machine(lambda p, a: mask >> (2*p+a) & 1,
                        lambda p, q, a: table[4*p+2*q+a])
            for p in (0, 1):
                for w in samples:
                    q, out, pairs = paired(m, p, w)
                    self.assertEqual((q, out), m.turn(p, w))
                    self.assertEqual("".join(str(x.bit) for x in pairs), out)
                    self.assertTrue(all(x.writer+1 < x.reader for x in pairs))

    def test_track(self):
        for p in (0, 1):
            for w in ("", "0000", "1101001", "100101101"):
                m = track("1101")
                self.assertEqual(paired(m, p, w)[1],
                                 w[p::2].replace("1", "1101") if p else w[::2])

    def test_instruction_selection(self):
        for goal in words(3):
            seed = leading(goal)
            self.assertEqual(len(seed), len(goal)+1)
            values = list(choices(seed, len(goal)+1))
            self.assertEqual("".join(str(p) for p, *_ in values), "0"+goal)
        for goal in ("0101"*20, "1"*27, "0"*31):
            self.assertEqual(instructions(leading(goal), len(goal)), goal)


if __name__ == "__main__":
    unittest.main()
