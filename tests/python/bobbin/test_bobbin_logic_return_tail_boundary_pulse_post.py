from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse_post as post
from research.general.orbits.orbits import EXE


class PostTest(TestCase):
    def test_single_literal_input(self):
        west, east = post.reference().left, post.reference().right
        self.assertEqual((len(west), len(east)), (632, 20))
        for m in range(25):
            x, y = (post.pair(m, b) for b in range(2))
            for b, row in enumerate((x, y)):
                self.assertEqual(row[post.pin(m)], b)
                self.assertEqual((row.left, row.right), (west, east))
                self.assertEqual((row.start+len(row.data)-1) % 20, 0)
            self.assertEqual(x.start, y.start)
            self.assertEqual(len(x.data), len(y.data))
            self.assertEqual([x.start+i for i, (u, v) in enumerate(zip(x.data, y.data))
                              if u != v], [post.pin(m)])

    def test_bounds(self):
        for m, b in ((-1, 1), (1, 2)):
            with self.assertRaises(ValueError):
                post.pair(m, b)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_alarm_and_heartbeat(self):
        for m in (0, 1, 5, 11):
            n = m+1
            silent = post.observe(post.pair(m, 0), n)
            alert = post.observe(post.pair(m, 1), n)
            self.assertEqual(silent.beats, "1"*(n+1))
            self.assertEqual(silent.alarms, ())
            self.assertEqual(alert.beats, "1"*n+"0")
            self.assertEqual(alert.alarms, (post.PERIOD*n+1440,))
            self.assertEqual(alert, post.observe(post.pair(m, 0), n, flip=(0, post.pin(m))))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_common_trace(self):
        for m in (1, 3):
            quiet = post.trace(post.reference(), m)[1]
            self.assertEqual(quiet, post.trace(post.pair(m-1, 0), m)[1])
            for row in (post.reference(m), post.pair(m-1, 1)):
                words = post.trace(row, m)[1]
                stop = m*post.PERIOD+12
                self.assertEqual(quiet[:stop], words[:stop])
                self.assertTrue(words[-5].startswith(post.MARK))
                self.assertEqual(words[-1][-1], "0")

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_late(self):
        for k in (0, 1, 3, 11):
            for row in (post.reference(), post.pair(k, 1)):
                self.assertEqual(post.late(row, k)[1:], ("1", ()))
                self.assertEqual(post.late(row, k, intervene=True)[1:],
                                 ("1", (post.PERIOD*k+1488,)))
