import unittest

from research.compass_queue.flare_dock import compass_queue_flare_dock as dock
from research.general.rule30.rule30 import words


class Dock(unittest.TestCase):
    def test_generated(self):
        for backend in ("auto", "python"):
            self.assertEqual(dock.contacts(("0", "1"), backend), (852127, (6, 98)))

    def test_collision(self):
        self.assertEqual(dock.contacts(("00", "10", "01", "11")),
                         (6815903, (6, 770, 6, 770)))
        self.assertEqual(dock.overlap(), 764)
        states = list(dock.LATE.states("10", 3))
        self.assertEqual(states[1], (1, "01"))
        self.assertEqual(states[-1], (1, "1"))
        self.assertEqual(list(dock.LATE.states("00", 3))[-1][1], "")

    def test_hidden_tail(self):
        for n in range(6):
            left = dock.encode(dock.LATE, "0", "0"+"0"*n)
            for suffix in words(n):
                if len(suffix) == n:
                    self.assertEqual(left, dock.encode(dock.LATE, "0", "0"+suffix))
        self.assertEqual(list(dock.LATE.states("001", 3))[-1], (1, "1"))
        self.assertEqual(list(dock.LATE.states("000", 3))[-1][1], "")

    def test_two_pass(self):
        for u in words(6):
            if u.count("1") < 2:
                continue
            a, b = (dock.verify(u, bit) for bit in range(2))
            self.assertEqual((a.index, a.site), (b.index, b.site))
            self.assertGreater(a.elapsed, b.elapsed)
            self.assertTrue(a.tape.startswith("0"))
            self.assertTrue(b.tape.startswith("1"))
            self.assertTrue(dock.admitted(a.word))
            self.assertTrue(dock.admitted(b.word))
            neg = list(dock.CASCADE.states(a.word, a.index+3))
            self.assertEqual(neg[-1], neg[-4])
        self.assertEqual(dock.verify("11", 1).elapsed, 16978154210667852128337996944)
        self.assertEqual(dock.verify("11", 0).elapsed, 2987348879434221307857229313682832)

    def test_routing(self):
        self.assertFalse(dock.admitted(""))
        for w in words(10):
            if len(w) >= 2:
                self.assertEqual(dock.admitted(w), dock.admitted(w[0]+"0"+w[2:]))
        for w in ("110100000", "110101100", "111100100"):
            self.assertFalse(dock.admitted(w))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            dock.schedule("01", 0)
        with self.assertRaises(ValueError):
            dock.schedule("11", 2)
        with self.assertRaises(ValueError):
            dock.small("111")
