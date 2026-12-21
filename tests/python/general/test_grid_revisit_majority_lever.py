import unittest

from research.general.grid_revisit import grid_revisit_majority_lever as lever


class LeverTests(unittest.TestCase):
    def test_index(self):
        self.assertEqual([lever.index(k) for k in range(9)], [0, 2, 3, 6, 8, 9, 11, 13, 15])
        for k in range(6):
            j = lever.index(k)
            for count in range(13):
                x = lever.memory(count << k, j+2)
                self.assertEqual((count%2) << j, x % (2 << j))
                self.assertEqual(x >> (j+1), lever.correction(k, count))

    def test_arithmetic(self):
        for k, w in ((0, (1, 2)), (1, (1,)), (2, (1,)), (3, (1,))):
            for value in range(1 << len(w)):
                for b in (0, 1):
                    for d in (0, 1):
                        with self.subTest(k=k, w=w, value=value, bit=b, data=d):
                            self.check_board(k, w, value, b, d)

    def check_board(self, k, w, value, b, d, backend="auto"):
        args = k, w, value, b, d
        count = sum(y*((value >> i) & 1) for i, y in enumerate(w))
        h = count % 2
        launch = lever.install(k, w)
        j = lever.index(k)
        neighbor = d ^ int(launch.template[:1]) ^ lever.correction(k, count)
        base = (1-b, h, neighbor)
        for edit in (None, 0, 1, 2):
            _, actual = lever.observe(*args, edit=edit, backend=backend)
            m, p, z = (cell ^ (edit == i) for i, cell in enumerate(base))
            expected = z ^ (((j+1)//2 & 1) & p) ^ (m | p)
            self.assertEqual(actual, (*base, m ^ p, expected))

    def test_python(self):
        self.check_board(0, (1,), 1, 0, 1, "python")

    def test_literals(self):
        w = (1, 1)
        launch = lever.install(1, w)
        x = lever.board(1, w, 0, 0, 0)
        self.assertEqual(x.start, -(launch.cut + lever.digit.WIDTH[0] + 14 + lever.index(1)))
        for bit, pin in enumerate(launch.pins + (x.start,)):
            changed = 1 << bit
            y = lever.board(1, w, (changed >> 1) % 4, changed & 1, changed >> 3)
            diff = [i+x.start for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v]
            self.assertEqual([pin], diff)
            self.assertEqual((x[pin], y[pin]), (0, 1))

    def test_domain(self):
        with self.assertRaises(ValueError):
            lever.index(-1)
        with self.assertRaises(ValueError):
            lever.board(0, (), 0, 2, 1)
        with self.assertRaises(ValueError):
            lever.observe(0, (), 0, 0, 1, edit=3)
