import unittest

from research.compass_queue.flare_reel_full.compass_queue_flare_reel_full import due, gather, install, port, replay
from research.general.rule30.rule30 import words


class ReelFullTests(unittest.TestCase):
    def test_all_words(self):
        for w in words(4):
            with self.subTest(w=w):
                a = replay(w)
                live = len(w) % 2 == 0 and "1" in w[1::2]
                self.assertEqual(a.vertical, None if live else due(len(w)))
                self.assertEqual(a.horizontal, None if live else due(len(w))-1)
                self.assertEqual(gather(a.contacts[len(w)].pairs), a.contacts[len(w)].tape)
                if len(w) <= 3:
                    ref = replay(w, backend="python")
                    self.assertEqual(ref.contacts, a.contacts)
                    self.assertEqual(ref.clock, a.clock)

    def test_single_literal(self):
        for n in range(1, 7):
            blank = install("0"*n)
            for i in range(n):
                x = install("0"*i+"1"+"0"*(n-1-i))
                self.assertEqual((x.left, x.start, x.right), (blank.left, blank.start, blank.right))
                changed = [j+x.start for j, (a, b) in enumerate(zip(blank.data, x.data)) if a != b]
                self.assertEqual(changed, [port(n, i)])
                self.assertEqual(x.data[changed[0]-x.start], "1")

    def test_odd_drain(self):
        r = replay("11111")
        self.assertEqual(r.contacts[5].tape, "0001000100")
        self.assertEqual(r.contacts[15].tape, "0000")
        self.assertEqual(r.contacts[19].tape, "")
        self.assertLess(r.contacts[-1].tick, r.horizontal)

    def test_productive(self):
        live = replay("1101")
        self.assertEqual(live.contacts[4].pairs, ("00", "01", "10", "01"))
        self.assertEqual(live.contacts[4].tape, "000101")
        self.assertEqual([c.tape for c in live.contacts[-8:]], ["101", "0101"]*4)
        self.assertIsNone(live.vertical)

    def test_empty(self):
        r = replay("")
        self.assertEqual((len(r.contacts), r.horizontal, r.vertical), (1, 49, 50))
        with self.assertRaises(ValueError):
            replay("1?")
