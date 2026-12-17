from unittest import TestCase, skipUnless

from research.moving.link_handoff.moving_link_handoff import initial, replay
from research.general.orbits.orbits import EXE


class MovingLinkHandoff(TestCase):
    def test_one_cell(self):
        a = initial(3, False)
        b = initial(3, True)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.right, b.right)
        self.assertEqual([i for i in range(a.start, a.start+239) if a[i] != b[i]],
                         [3*41+28])

    def test_reference(self):
        for send in (False, True):
            self.assertEqual(replay(0, send, "python", "1101"),
                             ("python", 112 if send else None))

    @skipUnless(EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for n in (0, 1, 5, 13):
            for send in (False, True):
                mode, first = replay(n, send, tail="010111")
                self.assertNotEqual(mode, "python")
                self.assertEqual(first, 112+129*n if send else None)
