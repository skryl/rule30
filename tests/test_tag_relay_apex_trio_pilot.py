import os
import random
import unittest

from research.tag_relay_apex.synth import tag_relay_apex_trio as trio
from research.tag_relay_apex.trio_pilot import tag_relay_apex_trio_pilot as p
from research.tag_relay_apex.beat.tag_relay_apex_beat import MARK


def double_hits(script, limit):
    return [j for j in range(limit) if trio.action(script[j:j+6], 5) == 5
            and trio.action(script[j+6:j+14], 5) == 5]


class TrioPilotTests(unittest.TestCase):
    def test_no_rotated_card_signature(self):
        for card in trio.CARDS:
            self.assertEqual(double_hits(trio.body(card)*2, 51), [])
        self.assertEqual(double_hits(p.LEAD, 38), [14, 28])
        self.assertNotEqual(trio.action(p.LEAD[42:48], 5), 5)

    def test_input_test(self):
        for i in range(16):
            self.assertEqual(p.logical(p.LEAD, i), (14,) if i == 5 else ())
            self.assertEqual(p.INVERSE[trio.action(p.LEAD, i)], i)

    def test_stream(self):
        rng = random.Random(2616)
        tables = [trio.IDENTITY, (5,)*16, tuple(rng.sample(range(16), 16))]
        tables += [tuple(rng.choices(range(16), k=16)) for _ in range(4)]
        script = "".join(p.block(f) for f in tables)
        self.assertEqual(len(script), len(tables)*867)
        for i in range(16):
            j, hits = i, []
            for k, f in enumerate(tables):
                if j == 5:
                    hits.append(867*k + 14)
                j = f[j]
            self.assertEqual(trio.action(script, i), j)
            self.assertEqual(p.logical(script, i), tuple(hits))

    def test_probe_count_and_offsets(self):
        indices = tuple(range(7))+p.GUARDS+p.PILOT
        self.assertEqual(len(set(indices)), 26)
        self.assertEqual((p.WINDOW, p.OFFSET, p.TICKS), (745143, 374677, 23072604))
        s = ["0"]*p.WINDOW
        s[:7] = MARK
        for j in p.GUARDS+p.PILOT:
            s[j] = "1"
        self.assertEqual(p.detect("".join(s)), (0,))
        s[-1] = "0"
        self.assertEqual(p.detect("".join(s)), ())

    @unittest.skipUnless(os.environ.get("APEX_PILOT_FULL"), "two million-tick orbits")
    def test_raw_positive_and_control(self):
        for i in (5, 0):
            v = p.replay(i)
            self.assertGreater(v.candidates, 10)
            self.assertEqual(v.hits, (374677,) if i == 5 else ())


if __name__ == "__main__":
    unittest.main()
