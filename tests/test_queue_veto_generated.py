from unittest import TestCase

from research.queue_veto.generated.queue_veto_generated import STAMP, plate, replay, source


class QueueVetoGenerated(TestCase):
    def test_source(self):
        for n in (0, 1, 3, 20, 100):
            a, fire = source(n, 0)
            z, later = source(n, 1)
            self.assertEqual(a, "01"+"0"*(3*n)+"1")
            self.assertEqual(z, "1"+a[1:])
            self.assertEqual(fire, (1 << (len(a)+301))-7)
            self.assertGreater(later, fire)

    def test_generated(self):
        self.assertEqual(len(STAMP), 187)
        for n, tap in enumerate((-7, -16, -23)):
            k = 3*n+3
            a, z = (plate(k, b)[1] for b in (0, 1))
            self.assertEqual([i+1 for i, (x, y) in enumerate(zip(a.data, z.data))
                              if x != y], [31])
            _, fire = replay(n, 0)
            _, quiet = replay(n, 1)
            _, edited = replay(n, 0, veto=True)
            self.assertEqual((fire[1], quiet[1]), (tap, tap))
            self.assertEqual((fire[-1], quiet[-1], edited[-1]), (72, None, None))
            self.assertNotEqual(fire[2][-1], quiet[2][-1])
            self.assertEqual(edited, (fire[0], *quiet[1:]))
            if n <= 1:
                self.assertEqual(fire, replay(n, 0, "python")[1])
                self.assertEqual(quiet, replay(n, 1, "python")[1])
                self.assertEqual(edited, replay(n, 0, "python", veto=True)[1])

    def test_domain(self):
        for args in ((-1, 0), (0, 2)):
            with self.assertRaises(ValueError):
                source(*args)
            with self.assertRaises(ValueError):
                plate(*args)
        with self.assertRaises(ValueError):
            replay(0, 1, veto=True)
