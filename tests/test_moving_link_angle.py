from unittest import TestCase

from research.moving.link_angle.moving_link_angle import bit, generate, verify


class MovingLinkAngle(TestCase):
    def test_small_profiles(self):
        for p in (0, 1, 41, 85, 433, 532):
            book = generate(p)
            self.assertTrue(verify(p, book))
            self.assertEqual(book[-1].z, 1-bit(p+1))

    def test_coverage(self):
        book = generate(85)
        root = book.pop()
        self.assertEqual({node.rule for node in book}, {0, 1, 2})
        for broken in (root._replace(before=root.before-1),
                       root._replace(after=root.after-1),
                       root._replace(z=1-root.z),
                       root._replace(children=root.children[:1]),
                       root._replace(children=(0, len(book)))):
            self.assertFalse(verify(85, book+[broken]))
