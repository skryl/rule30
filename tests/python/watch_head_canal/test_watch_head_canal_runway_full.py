from unittest import TestCase, skipUnless

from research.watch_head_canal.runway_full.watch_head_canal_runway_full import (
    EXE, INVERSE, K, PACKET, Q, SAFE, T, TIME, WALL, WEST, change, common,
    contact, install, replay, target, trials, upper,
)


class RunwayPatch(TestCase):
    def test_parameters(self):
        self.assertEqual((T, Q, WEST), (33148, 1357058, 1326911))
        self.assertEqual(upper("0") ^ upper("1"), 1 << 32)
        for a, i in (("0", 21), ("1", 24)):
            self.assertEqual(upper(a+"1") ^ upper(a+"0"), 1 << i)
        self.assertEqual(len(set(trials())), 16)
        for w in ("01", "1", "11", "10"):
            k, t = contact(w)
            self.assertEqual(T+t+129*(K-k), TIME[w])
        self.assertEqual(change("10", "birth"), (770, Q+770+18))
        self.assertEqual(change("10", "head", 2), (7090, Q+7090+8+82))
        with self.assertRaises(ValueError):
            upper("000")
        with self.assertRaises(ValueError):
            change("01", "miss")
        with self.assertRaises(ValueError):
            replay("00", scan=True, preview=True)
        for n in (7, 10, 538, 540, 541):
            self.assertEqual(len(target(n)), n)
            self.assertEqual(target(n)[:-7][::-1], (WALL*2)[82:82+n-7])

    @skipUnless(INVERSE.is_file() and EXE.is_file(), "run make preload_fast orbit_fast")
    def test_shared_prefix(self):
        _, pre = common()
        self.assertEqual(pre[-66296:], common(width=36150)[1])
        for w in TIME:
            _, row = install(w, 1)
            self.assertEqual((len(row.data), row.start, row.left, row.right),
                             (1357094, 42, WALL, "0"))
            self.assertEqual(row.data[:-37], pre)
            self.assertEqual(int(row.data[-37:][::-1], 2), upper(w))

    @skipUnless(INVERSE.is_file() and EXE.is_file(), "run make preload_fast orbit_fast")
    def test_every_contact(self):
        for w, edit in trials():
            with self.subTest(tape=w, edit=edit):
                _, _, _, s, t, value, hit = replay(w, edit, 11, preview=True)
                if edit or w not in TIME:
                    self.assertIn(value, SAFE)
                    self.assertIsNone(hit)
                else:
                    self.assertEqual(value, PACKET)
                    self.assertEqual(hit, TIME[w]+11*129)
                    self.assertEqual(t+s//41*129, hit)
