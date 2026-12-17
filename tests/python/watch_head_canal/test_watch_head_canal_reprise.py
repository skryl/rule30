import unittest

from research.watch_head_canal.reprise import watch_head_canal_reprise as m


class Reprise(unittest.TestCase):
    def test_installation(self):
        m.check_tail()
        for mode in m.MODES:
            x, y = m.install(mode, 1), m.install(mode, 0)
            self.assertEqual((len(x.data), len(x.left), x.right), (83, 137, "0"))
            self.assertEqual([i for i in range(83) if x[i] != y[i]], [73])
            self.assertEqual(m.edits(mode, 1, m.FLAG), ())
        self.assertEqual(m.edits("direct", 1, "first:0110"), ())
        self.assertEqual(len(set(m.cases())), 57)

    @unittest.skipUnless(m.EXE.is_file(), "make orbit_fast")
    def test_all(self):
        for job in m.cases():
            with self.subTest(job=job):
                self.assertEqual(m.replay(*job)[1], m.expected(*job))

    @unittest.skipUnless(m.EXE.is_file(), "make orbit_fast")
    def test_scalar(self):
        for mode in m.MODES:
            self.assertEqual(m.replay(mode, 1, backend="scalar")[1], m.expected(mode, 1))


if __name__ == "__main__":
    unittest.main()
