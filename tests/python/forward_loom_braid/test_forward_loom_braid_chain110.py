from itertools import product
import unittest

from research.forward_loom_braid.chain110.forward_loom_braid_chain110 import board, replay


class TestBraidChain110(unittest.TestCase):
    def test_all_replacements(self):
        for m, k in product(range(8), repeat=2):
            actual = f"{k:03b}"
            trace = replay(f"{m:03b}", replace={0: actual}, target="1010",
                           east="011011", right="110", backend="python")
            self.assertEqual(trace.turns[0].before, f"{m:03b}")
            self.assertEqual(trace.turns[0].inputs, actual)
            self.assertEqual(trace.final, (110 >> k) & 1)

    def test_chain(self):
        trace = replay("101001110", target="11011", right="1")
        self.assertEqual([r.inputs for r in trace.turns], ["101", "100", "011", "110"])
        self.assertEqual([r.answer for r in trace.turns], [1, 0, 1, 1])

    def test_persistent_contact(self):
        bits = "0"+"11"*120
        x = replay(bits, right="11001")
        y = replay(bits, right="11001", replace={0: "1--"})
        self.assertTrue(all(a.answer != b.answer for a, b in zip(x.turns, y.turns)))
        self.assertEqual([t.answer for t in x.turns], [1, 0]*60)

    def test_all_rounds(self):
        pairs = ["01", "10", "00", "11"]*32
        planned = replay("1"+"00"*len(pairs), replace={i: "-"+s for i, s in enumerate(pairs)})
        changed = replay("1"+"".join(pairs))
        self.assertEqual([(t.inputs, t.answer) for t in planned.turns],
                         [(t.inputs, t.answer) for t in changed.turns])

    def test_layout(self):
        x = board("00111")
        y = board("10111")
        self.assertEqual(x.start, -86)
        self.assertEqual(len(x.data), 98)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [11])

    def test_empty(self):
        self.assertEqual(replay("1").final, 1)
        with self.assertRaises(ValueError):
            replay("10")


if __name__ == "__main__":
    unittest.main()
