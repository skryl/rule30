import unittest

from research.queue_veto.fuse_reverse.queue_veto_fuse_reverse import predecessors
from research.queue_veto.fuse_splice.queue_veto_fuse_splice import bare, checked, generate


def unpack(groups, width, count, i):
    return (groups[i//count] >> (width*(i % count))) % (1 << width)


def tile(book, i):
    x = unpack(book, 235, 192, i)
    p, n = x % 256, (x >> 8) % 256
    d, weight, target = (x >> 16) % 32-1, (x >> 21) % 512, (x >> 30) % 8192
    return p, bytes((x >> (43+j)) & 1 for j in range(n)), d, weight, target


class SpliceTests(unittest.TestCase):
    def test_regeneration(self):
        self.assertEqual(generate(), (checked("Book"), checked("Entry")))

    def test_inverse(self):
        # Direct inversion with all four eastern pairs instead of
        # the synchronized forward check used by the Lean proof.
        book, entries = checked("Book"), checked("Entry")
        rows = [tile(book, i) for i in range(4800)]
        self.assertEqual(len(set(rows)), 4743)
        for p, word, d, weight, j in rows:
            q, prefix, _, nxt, _ = rows[j]
            self.assertEqual((p-39-d) % 143, q)
            self.assertGreaterEqual(3*d+weight, 26+nxt)
            self.assertNotEqual(word[:1], bare(p, 1))
            goal = bare(p-71, 32-d)+prefix
            for row in predecessors(p, word):
                self.assertTrue(bytes(row).startswith(goal))
        for i in range(143*11):
            p, h = divmod(i, 11)
            j, d = divmod(unpack(entries, 17, 143, i), 16)
            q, word, _, weight, _ = rows[j]
            self.assertEqual((p+d) % 143, q)
            self.assertLessEqual(3*d+weight, 359)
            self.assertLessEqual(d+len(word), 184)
            target = bytearray(bare(p+13*h, 184))
            target[0] ^= 1
            self.assertTrue(target.startswith(bare(p, d)+word))
