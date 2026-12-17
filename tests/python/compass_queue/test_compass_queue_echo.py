from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode, header
from research.compass_queue.echo.compass_queue_echo import Echo, Head, read_only, replay
from research.general.rule30.rule30 import Program


class TestCompassQueueEcho(TestCase):
    def test_scan(self):
        # A simultaneous 1 is a tie. Nothing farther left may be queried.
        for m, n in product(range(6), repeat=2):
            def cell(h):
                self.assertGreaterEqual(h.ray, -3-min(m, n))
                return h.ray == -3-(m if h.tick == 0 else n)
            reader = Echo(cell, 1, 1)
            self.assertEqual(reader.deeper(Head(), Head(32)), n > m)

    def test_short_words(self):
        p = Program(("",))
        for n in range(3):
            for bits in product("01", repeat=n):
                word = "".join(bits)
                _, events = replay(p, word, 3, "python")
                self.assertEqual([e.reading.bit for e in events], [*word, None])
                self.assertTrue(all(e.anchors is None for e in events))
                self.assertIsNone(events[-1].target)

    def test_copies(self):
        reader = Echo(None, 2, 4)
        for m in range(12):
            self.assertEqual(reader.copy(Head(256), Head(256+256*m), Head(512)),
                             Head(512+256*m))

    def test_rule_and_slot(self):
        with patch("research.compass.tally.compass_tally.Board.distance", side_effect=AssertionError("tap lookup")):
            _, events = replay(Program(("1", "0")), "1", 3)
        self.assertEqual([e.reading.bit for e in events], ["1", "1", "0"])
        self.assertEqual([e.phase for e in events], [0, 1, 0])
        self.assertEqual([e.count for e in events], [3, 2, 0])
        self.assertEqual(events[0].anchors, (Head(2304), Head(6400)))
        self.assertEqual(events[1].anchors, (Head(30976), Head(63744)))
        self.assertEqual([e.target.tick for e in events], [12544, 80128, 129280])

    def test_nonempty_survivor(self):
        _, events = replay(Program(("0", "")), "10", 2)
        self.assertEqual(events[0].target, Head(65792))
        self.assertEqual(events[0].anchors, (Head(22784), Head(55552)))
        self.assertEqual(events[1].reading.bit, "0")

    def test_empty_appendant_and_mark(self):
        p = Program(("1", ""))
        reader, grid = read_only(encode(p, "1"), 2, len(header(p)))
        self.assertTrue(reader.marked(0))
        self.assertFalse(reader.marked(1))
        self.assertEqual(reader.observe().count, 3)
        self.assertTrue(reader.marked(1))
        self.assertEqual(reader.observe().count, 0)
        self.assertFalse(reader.marked(0))
        self.assertIsNone(reader.observe().target)
        grid.verify()

    def test_two_letters_appended(self):
        _, (event,) = replay(Program(("10",)), "1", 1)
        self.assertEqual((event.count, event.target), (19, Head(156160)))

    def test_invalid(self):
        for call in (lambda: Echo(None, 0, 1), lambda: Echo(None, 2, 3),
                     lambda: Echo(None, 2, 4).marked(2),
                     lambda: replay(Program(("1",)), "", 0)):
            with self.assertRaises(ValueError):
                call()
