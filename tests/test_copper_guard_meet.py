from unittest import TestCase

from research.copper_guard.meet.copper_guard_meet import EMPTY, INPUT, PIN, PROGRAM, START, STOP, install, replay, source


class TestGuardMeet(TestCase):
    def test_source(self):
        self.assertEqual(source("1"), ((0, "1"), (100, "11"), (108, "1"),
                                      (444, "01"), (540, "1"), (604, "")))
        self.assertEqual(source("110")[3:], ((444, "11"), (2012, "111"), (2076, "11")))
        states = list(PROGRAM.states("110", 15))
        self.assertEqual(states[9], states[15])
        self.assertTrue(all(w for _, w in states))

    def test_patch(self):
        x, y = map(install, INPUT)
        self.assertEqual((x.start, y.start), (START, START))
        self.assertEqual((len(x.data), len(y.data)), (18178, 18178))
        self.assertEqual((x.left, x.right), (y.left, y.right))
        self.assertEqual([i for i in range(START, STOP+1) if x[i] != y[i]], [PIN])
        self.assertEqual((x[PIN], y[PIN]), (0, 1))
        for w in ("", "0", "10", "111"):
            with self.assertRaises(ValueError):
                install(w)

    def test_contact(self):
        for mode in ("auto", "python"):
            self.assertEqual(replay("1", mode)[1:], ("0", (EMPTY,)))
            self.assertEqual(replay("110", mode)[1:], ("1", ()))
            self.assertEqual(replay("1", mode, edit=True)[1:], ("0", ()))
            self.assertEqual(replay("110", mode, edit=True)[1:], ("1", (516, 534, 574)))
