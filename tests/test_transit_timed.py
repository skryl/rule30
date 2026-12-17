import unittest

from research.general.rule30.rule30 import Program
from research.transit.timed.transit_timed import replay


class TimedTests(unittest.TestCase):
    def test_queue_late_bit_rejects(self):
        _, (event,) = replay("queue", Program(("0", "")), "10")
        self.assertEqual((event.pop, event.end), (256, 65792))
        self.assertEqual([(w.exponent, w.second, w.accepted) for w in event.windows],
                         [(0, None, False), (3, 6400, False), (6, 55552, True)])

    def test_queue_uses_the_appended_symbols(self):
        _, events = replay("queue", Program(("1", "0")), "1", 4)
        self.assertEqual([e.head for e in events], ["1", "1", "0", None])
        self.assertEqual([e.end for e in events], [12544, 80128, 129280, 522496])

    def test_ring_survivor(self):
        _, (event,) = replay("ring", Program(("0", "", "")), "10")
        self.assertEqual((event.pop, event.end), (32, 1557536))
        self.assertEqual([w.exponent for w in event.windows], [0, 4, 8])
        self.assertEqual(event.windows[-1].second, 1174048)

    def test_ring_fresh(self):
        _, events = replay("ring", Program(("0", "", "")), "1", 3)
        self.assertEqual([e.head for e in events], ["1", "0", None])
        self.assertEqual(events[0].end, 97376)

    def test_one_and_two_launch_probes(self):
        for word in ["", "0", "1", "00", "01", "10", "11"]:
            with self.subTest(word=word):
                _, events = replay("ring", Program(("", "", "")), word, 3)
                self.assertEqual([e.head for e in events], [*word, None])
                self.assertTrue(all(not e.windows for e in events))

    def test_empty_queue_and_idle(self):
        _, events = replay("queue", Program(("",)), "0", 2)
        self.assertEqual([e.head for e in events], ["0", None])
        self.assertTrue(all(not e.windows for e in events))
