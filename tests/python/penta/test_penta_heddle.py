from unittest import TestCase, main

from research.general.orbits.orbits import sample
from research.penta.heddle.penta_heddle import alarm, duration, head, install, key, launch, point, replay


class Heddle(TestCase):
    def test_pair(self):
        n = 4
        x, y = install(n, 0), install(n, 1)
        self.assertEqual((x.start, x.left, x.data[:-1], x.right),
                         (y.start, y.left, y.data[:-1], y.right))
        self.assertEqual((x.data[-4:], y.data[-4:]), ("1100", "1101"))
        for b in (0, 1):
            z = replay(n, b)
            self.assertEqual(z.launch, 3413)
            self.assertEqual(z.last, (91, 3322))
            self.assertEqual(z.generated, str(1-b)*8)
            self.assertEqual(z.alarm, 6727 if b else None)
            self.assertEqual(z.reversed, None if b else 6727)

    def test_past_and_future(self):
        n = 1
        for b in (0, 1):
            z = replay(n, b)
            x = install(n, b)
            for t in range(duration(n)+1):
                self.assertEqual(alarm(x, n, point(n, t)), z.reversed)

    def test_write_contact(self):
        n = 2
        for b in (0, 1):
            z = replay(n, b)
            x = install(n, b)
            for k, j, m, value in z.masks:
                if k >= 2*n:
                    continue
                w, u = key(k, j), head(n, m)
                self.assertEqual(value, str(b))
                self.assertLess(head(n, k), w)
                self.assertLess(w, u)
                windows = [(*point(n, a), 1) for a in (head(n, k), w, u)]
                _, bits = sample(x, windows, flip=point(n, w))
                self.assertEqual(bits, ["1", value, str(b)])
                self.assertEqual(alarm(x, n, point(n, w)), z.reversed)

    def test_reference_clock(self):
        n = 1
        for b in (0, 1):
            x = install(n, b)
            z = replay(n, b)
            _, col = sample(x, [(i, 2, 1) for i in range(z.through+1)])
            self.assertEqual(col[11:-1], col[:-12])
            self.assertEqual(col[-12], "1")
            self.assertEqual(col[-1], str(1-b))
            self.assertEqual(x[launch(n)], b)


if __name__ == "__main__":
    main()
