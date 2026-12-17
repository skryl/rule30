import unittest

from research.quick.activity import quick_activity as active


class Activity(unittest.TestCase):
    def test_strips(self):
        self.assertEqual(active.exclude(False), (24, 29))
        self.assertEqual(active.exclude(True), (12, 12))

    def test_tight_bounds(self):
        _, late = active.replay(active.LATE, 128)
        _, busy = active.replay(active.BUSY, 128)
        self.assertEqual([v.signal for v in late[:17]], [False]*16 + [True])
        self.assertEqual([v.signal for v in busy[:9]], [True]*8 + [False])
        self.assertTrue(late[16].transfer)
        self.assertEqual((late[16].data, late[16].output), (0, 0))

    def test_one_site(self):
        for w in (11, 19, 27, active.LATE, active.BUSY, 0xFEDCBA9876543213):
            _, normal = active.replay(w, 55)
            i = next(i for i, e in enumerate(normal) if e.transfer)
            _, changed = active.replay(w, 55, i)
            self.assertEqual(normal[:i], changed[:i])
            self.assertEqual(normal[i].captured, changed[i].captured)
            self.assertEqual(normal[i].signal, changed[i].signal)
            self.assertNotEqual(normal[i].output, changed[i].output)
            self.assertNotEqual(normal[i].alarm, changed[i].alarm)
            self.assertEqual(changed[i+1].prefix[:2], str(changed[i].output)*2)

    def test_alternate_cone(self):
        for w in (0, 7, active.LATE):
            self.assertEqual(active.replay(w, 22, backend="python")[1],
                             active.replay(w, 22)[1])

    def test_bad_edit(self):
        with self.assertRaises(ValueError):
            active.replay(active.LATE, 20, 1)
        with self.assertRaises(ValueError):
            active.replay(4, 10)
