from unittest import TestCase

from research.queue_veto.rewrite.queue_veto_rewrite import replay, source


class QueueVetoRewrite(TestCase):
    def test_repeated_writes(self):
        for n in (0, 1, 4, 11, 91):
            k, writes, date, mark = source(n, 0)
            self.assertEqual((k, writes, mark), (2*n+6, 2*n+4, k))
            body = 103*sum(64**i for i in range(n+2))
            self.assertEqual(date, ((body+1) << (k+2))+2)
            j, extra, later, mark = source(n, 1)
            self.assertEqual((j, extra, mark), (k, writes+1, None))
            self.assertGreater(later, date)

    def test_approach(self):
        for n, ray in enumerate((-18, -26, -30, -35)):
            date = source(n, 0)[2]
            _, (tap, first, active) = replay(n, 0)
            _, (a, silent, quiet) = replay(n, 1)
            _, (z, suppressed, edited) = replay(n, 0, veto=True)
            self.assertEqual((tap, a, z), (ray, ray, ray))
            self.assertEqual((first, silent, suppressed), (date+72, None, None))
            delay = 31-ray
            self.assertEqual(active[delay][:-1], quiet[delay][:-1])
            self.assertEqual(active[delay][-1]+quiet[delay][-1], "01")
            self.assertEqual(active[:delay+1], edited[:delay+1])
            self.assertEqual(quiet[delay+1:], edited[delay+1:])

    def test_scalar(self):
        for b, veto in ((0, False), (1, False), (0, True)):
            self.assertEqual(replay(0, b, veto=veto)[1],
                             replay(0, b, "python", veto=veto)[1])

    def test_invalid(self):
        for args in ((-1, 0), (0, 2)):
            with self.assertRaises(ValueError):
                source(*args)
        with self.assertRaises(ValueError):
            replay(0, 1, veto=True)
