import unittest

from research.watch_head_canal.welcome import watch_head_canal_welcome as recv


class WelcomeTests(unittest.TestCase):
    def test_minimum(self):
        loop = recv.PLATE*2
        self.assertEqual(len({loop[k:k+4] for k in range(137)}), 16)
        self.assertIsNone(recv.detect(loop))
        self.assertEqual(recv.detect("00100000"), 7)

    @unittest.skipUnless(recv.EXE.is_file(), "make orbit_fast")
    def test_first(self):
        self.assertEqual(recv.append("0")[1:], (None, None, None))
        self.assertEqual(recv.append("1")[1:], (117953, 117979, 118205))
        for index in (0, 1):
            observed = recv.append("", guard=True, n=index, backend="scalar")
            self.assertEqual(observed[1:], tuple(k+8905*index for k in (3695, 3721, 3947)))

    @unittest.skipUnless(recv.EXE.is_file(), "make orbit_fast")
    def test_east(self):
        for edits in ((75,), (75, 80, 91), tuple(range(75, 111))):
            self.assertEqual(recv.replay(0, 2, errors=edits)[1:], (3695, 3721, 3947))
        with self.assertRaises(ValueError):
            recv.replay(0, 2, errors=(74,))
        with self.assertRaises(ValueError):
            recv.replay(1, 0, errors=(75,))


if __name__ == "__main__":
    unittest.main()
