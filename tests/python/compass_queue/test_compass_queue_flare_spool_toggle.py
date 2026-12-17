import unittest

from research.compass_queue.flare_spool.compass_queue_flare_spool import replay as ordinary
from research.compass_queue.flare_spool_toggle.compass_queue_flare_spool_toggle import change, replay


class SpoolToggleTests(unittest.TestCase):
    def test_every_position(self):
        for n in range(6):
            for last in "01":
                for q in range(n+1):
                    with self.subTest(n=n, last=last, q=q):
                        raw = replay(n, last, q)
                        ref = replay(n, last, q, backend="python")
                        self.assertEqual(raw.clock, ref.clock)
                        self.assertEqual(raw.contacts, ref.contacts)
                        self.assertEqual(raw.first, 1194+1144*n if last == "1" else None)

    def test_swap(self):
        n = 7
        for last in "01":
            old = ordinary(n, last)
            new = ordinary(n, str(1-int(last)))
            for q in (0, 2, n):
                j, pin = change(n, q)
                r = replay(n, last, q)
                self.assertEqual(r.contacts[:j], old.contacts[:j])
                self.assertEqual(r.contacts[j].raw, 1-int(last))
                self.assertEqual(pin, (r.contacts[j].tick, r.contacts[j].site))
                self.assertEqual([e.tape for e in r.contacts[j:]],
                                 [e.tape for e in new.contacts[j:]])
                self.assertEqual(r.first, new.first)

    def test_long_delay(self):
        n, q = 19, 16
        j, (tick, site) = change(n, q)
        for last in "01":
            r = replay(n, last, q)
            self.assertEqual(site, 10+286*q)
            self.assertEqual(r.contacts[j].tape, "00"*q+str(1-int(last)))
            lone = r.contacts[4*n+3]
            self.assertEqual(lone.site, 10)
            self.assertEqual(lone.tick-tick, 572*q)
            self.assertEqual(lone.raw, 1-int(last))
            if r.first is not None:
                self.assertEqual(r.first-tick, 572*q+15)

    def test_reject(self):
        for n, q in ((0, 1), (2, -1), (False, 0), (3, 0.5)):
            with self.assertRaises(ValueError):
                replay(n, "1", q)
