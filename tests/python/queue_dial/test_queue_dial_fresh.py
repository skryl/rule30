import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.fresh.queue_dial_fresh import decode, replay, update


class EntryTests(unittest.TestCase):
    def test_register(self):
        # Each of the thirteen states appears twice, once with and
        # once without a successful incoming flag.
        states = list(range(13))*2
        lanes = tuple(sum(((s >> j) & 1) << i for i, s in enumerate(states)) for j in range(4))
        moved = update(lanes, (1 << 13)-1)
        actual = [sum(((x >> i) & 1) << j for j, x in enumerate(moved)) for i in range(26)]
        self.assertEqual(actual, list(range(1, 13))+[5]+list(range(13)))

    def test_old_side_changes_meaning(self):
        self.assertIsNone(decode(None, 1))
        self.assertIsNone(decode(True, 1))
        self.assertIsNone(decode(False, 4))
        self.assertIs(decode(True, 4), True)
        self.assertIs(decode(True, 3), False)
        self.assertIs(decode(False, 12), False)
        self.assertIs(decode(False, 8), True)

    def test_each_short_word(self):
        for w in words(2):
            with self.subTest(w=w):
                _, visits, count = replay(Program(("",)), w, 3, west=1)
                self.assertEqual([s.head for s in visits], [b == "1" for b in w]+[None])
                self.assertEqual(visits[-1].tick, count)
                if len(w) == 2:
                    self.assertEqual(visits[-1].state, 4 if w[-1] == "0" else 1)
                self.assertIsNone(visits[-1].contact)

    def test_initial_empty(self):
        _, visits, count = replay(Program(("",)), "", 2)
        self.assertEqual((visits[0].marker, visits[0].state, count), (0, 1, 9))
        self.assertIsNone(visits[0].head)

    def test_freshly_appended_zero(self):
        _, visits, count = replay(Program(("0",)), "1", 3, west=1)
        self.assertEqual([s.head for s in visits], [True, False, None])
        self.assertEqual([s.tick for s in visits], [132, 777, 2058])
        self.assertEqual([s.marker for s in visits], [7, 16, 19])
        self.assertEqual([s.state for s in visits], [4, 3, 4])
        self.assertEqual(visits[0].release+4*128, visits[1].tick)
        self.assertEqual(visits[1].release, count)

    def test_recurrent_high(self):
        _, visits, count = replay(Program(("1",)), "1", 3, west=2)
        self.assertEqual([s.head for s in visits], [True]*3)
        self.assertEqual([s.marker for s in visits], [1, 8, 16])
        for x, y in zip(visits, visits[1:]):
            self.assertEqual(x.release+6*x.rear, y.tick)
        self.assertEqual(count, visits[-1].release+6*visits[-1].rear)

    def test_phase_and_composite_word(self):
        _, visits, _ = replay(Program(("0", "1")), "10", 4, stride=113)
        self.assertEqual([s.head for s in visits], [True, False, False, None])
        self.assertEqual([s.slot for s in visits], [0, 1, 0, 1])

    def test_small_scalar(self):
        _, visits, _ = replay(Program(("",)), "0", 2, backend="scalar")
        self.assertEqual([s.head for s in visits], [False, None])

    def test_invalid(self):
        for args in ({"west": 0}, {"stride": 0}):
            with self.assertRaises(ValueError):
                replay(Program(("",)), "0", 1, **args)
