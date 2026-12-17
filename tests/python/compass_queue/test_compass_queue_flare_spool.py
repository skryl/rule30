import unittest

from research.compass_queue.flare_spool.compass_queue_flare_spool import install, replay, seed


class SpoolTests(unittest.TestCase):
    def test_raw(self):
        for n in (0, 1, 2, 5):
            for b in "01":
                a = replay(n, b)
                ref = replay(n, b, backend="python")
                self.assertEqual(a.contacts, ref.contacts)
                self.assertEqual(a.clock, ref.clock)
                self.assertEqual(a.first, None if b == "1" else 1194+1144*n)

    def test_install(self):
        for n in range(8):
            a = install(seed(n, "0"))
            b = install(seed(n, "1"))
            self.assertEqual((a.left, a.right, a.start), (b.left, b.right, b.start))
            self.assertEqual((a.data, b.data), ("0", "1"))
            self.assertEqual(a.start, 26+286*(2*n+2))

    def test_generated(self):
        for n in (0, 1, 8, 17):
            a, b = (replay(n, bit) for bit in "01")
            for i in range(2*n+2, 4*n+4):
                short, long = a.contacts[i], b.contacts[i]
                self.assertEqual((short.tick, short.site), (long.tick, long.site))
                self.assertEqual(short.tape, "0"*(4*n+4-i))
                self.assertEqual(long.tape, short.tape[:-1]+"1")
            self.assertEqual(a.contacts[-2].site, 10)
            self.assertEqual(a.contacts[-3].site, 21)
            self.assertEqual(a.contacts[-2].raw, 0)
            self.assertEqual(a.contacts[-1].tick-a.contacts[-2].tick, 15)

    def test_continuation(self):
        for n in (0, 3):
            events = replay(n, "1").contacts
            self.assertEqual([e.tape for e in events[-8:]], ["01", "1"]*4)
            self.assertEqual([e.site for e in events[-8:]], [21, 10]*4)

    def test_error(self):
        for w in ("", "1", "11", "0101"):
            with self.assertRaises(ValueError):
                install(w)
        with self.assertRaises(ValueError):
            replay(-1, "0")
