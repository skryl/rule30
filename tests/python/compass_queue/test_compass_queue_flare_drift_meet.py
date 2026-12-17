import unittest

from research.compass_queue.flare_drift_meet.compass_queue_flare_drift_meet import change, contact, date, install, observe
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class MeetTest(unittest.TestCase):
    def test_literals(self):
        a, b = install("00000"), install("01011")
        self.assertEqual((a.left, a.right, a.start), (b.left, b.right, b.start))
        self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, b.data))
                          if x != y], [597+858*i for i in (2, 4, 5)])
        self.assertEqual(contact(2), (1155, 1737))
        with self.assertRaises(ValueError):
            install("020")

    def test_reference(self):
        self.assertIsNone(observe("", backend="python").first)
        self.assertEqual(observe("1", backend="python").first, 2910)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_arbitrary_words(self):
        for w in words(4):
            r = observe(w)
            self.assertEqual(r.first is None, "1" not in w)
        self.assertEqual(observe("000000001001").pins, "0"*9+"1")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_every_intermediate_edit(self):
        for p in (1, 2, 4, 7):
            w = "0"*(p-1)+"11"
            for i in range(1, p+1):
                self.assertIsNone(change(w, i, p-i))
                self.assertEqual(change("0"*p, i, p-i), date(p))
                if i < p:
                    self.assertEqual(change(w, i), date(i))


if __name__ == "__main__":
    unittest.main()
