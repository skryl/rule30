from unittest import TestCase, skipUnless

from research.moving.link_course.moving_link_course import initial, replay
from research.general.orbits.orbits import EXE


class MovingLinkCourse(TestCase):
    def test_one_cell(self):
        a = initial(2, False)
        b = initial(2, True)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.right, b.right)
        self.assertEqual([i for i in range(a.start, a.start+269) if a[i] != b[i]], [184])

    def test_reference(self):
        self.assertEqual(replay(0, False, "python"), ("python", None, None))
        self.assertEqual(replay(0, True, "python"), ("python", 429, 430))
        self.assertEqual(replay(0, True, "python", diagnostic=True), ("python", None, None))

    @skipUnless(EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for n in (0, 1, 5, 13):
            mode, first, broken = replay(n, True, tail="1011001")
            self.assertNotEqual(mode, "python")
            self.assertEqual((first, broken), (429+129*n, 430+129*n))
            self.assertEqual(replay(n, False, tail="11001")[1:], (None, None))
            self.assertEqual(replay(n, True, diagnostic=True, tail="010")[1:], (None, None))
