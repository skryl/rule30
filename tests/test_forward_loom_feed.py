import unittest

from research.forward_loom.feed import forward_loom_feed as feed
from research.forward_loom.pair import forward_loom_pair as pair
from research.forward_loom.switch.forward_loom_switch import build, evaluate
from research.general.rule30.rule30 import words


class FeedTest(unittest.TestCase):
    def test_control_independent_of_first_literal(self):
        for w in words(7):
            self.assertEqual(feed.commands("0"+w), feed.commands("1"+w))
            ops = build(feed.commands("0"+w))
            self.assertEqual(len(ops), 4*(2*len(w)+1))
            for b in (0, 1):
                self.assertEqual(evaluate(ops, 0 if b else 2) == 0, pair.reference(str(b)+w))

    def test_lower_cells_match(self):
        for m in (0, 1):
            left, right = [feed.encode("mc", m, b, register_only=True) for b in (0, 1)]
            stop = 9+feed.geometry(m, 2)[2]-left.start
            self.assertEqual(left.start, right.start)
            self.assertEqual(left.data[:stop], right.data[:stop])
            self.assertNotEqual(left.data[stop:], right.data[stop:])

    def test_propagation(self):
        for w in ("", "01", "10000100", "100010000100"):
            _, trace, _ = feed.check(w, 0, full=False)
            self.assertEqual(trace[-1] == 0, pair.reference(w))
            if w.startswith("1"):
                _, edited, _ = feed.check(w, 0, edit=True, full=False)
                self.assertNotEqual(trace[-1] == 0, edited[-1] == 0)

    def test_reversed_alarm(self):
        self.assertEqual(feed.replay("c", 0, 1)[2], None)
        self.assertEqual(feed.replay("c", 0, 1, edit=True)[2], 65182)
        self.assertEqual(feed.replay("c", 0, 0)[2], 65182)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            feed.commands("?")
        with self.assertRaises(ValueError):
            feed.replay("s", 0, 0, edit=True)
        with self.assertRaises(ValueError):
            feed.geometry(-1, 0)
