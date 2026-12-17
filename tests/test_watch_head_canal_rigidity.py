from unittest import TestCase

from research.watch_head_canal.diagonal.watch_head_canal_diagonal import hop, jointly, survivors, witness
from research.watch_head_canal.rigidity.watch_head_canal_rigidity import B, ENTRY, possible, predecessor, verify


class CanalRigidity(TestCase):
    def test_inverse(self):
        for w in (1, 2, 5, 10, 31, 64, 69):
            for value in (0, 1, (1 << w)-1, 0x55555555555555555 % (1 << w)):
                for pair in range(4):
                    y = predecessor(value, w, pair)
                    self.assertEqual(y >> w, pair)
                    self.assertEqual((y ^ (y >> 1 | y >> 2)) % (1 << w), value)

    def test_guard(self):
        for i in range(533):
            for z in range(4):
                first = B[i-2] ^ (B[i-1] | (z & 1))
                second = B[i-1] ^ int(bool(z))
                self.assertEqual(bool(possible(i, z)), (first, second) == (B[i-42], B[i-41]))

    def test_no_complement(self):
        period = "".join(str(B[-40*t % 533]) for t in range(533))
        windows = {(period*2)[i:i+22] for i in range(533)}
        swap = str.maketrans("01", "10")
        self.assertFalse(windows & {x.translate(swap) for x in windows})
        self.assertEqual(period[225:246], period[292:313].translate(swap))

    def test_bad_certificate(self):
        def node(i, w, op, z, *children):
            return ENTRY.pack(0, i, w, op, 0, 1, *children, *([-1]*(4-len(children))), z, 0)

        for data, error in ((b"", "incomplete"), (b"x", "incomplete"),
                            (node(0, 2, 0, B[0]+2*B[1]), "guard"),
                            (node(0, 1, 1, 0, 0, 0), "link"),
                            (node(0, 2, 7, 2), "rule")):
            with self.assertRaisesRegex(ValueError, error):
                verify(data)
        i = next(k for k in range(533) if not B[k-1])
        z = 1-B[i]
        start = node(i, 2, 0, z)+node(i, 2, 0, z+2)
        with self.assertRaisesRegex(ValueError, "missing phase"):
            verify(start+node(i, 1, 1, z, 0, 1))
        with self.assertRaisesRegex(ValueError, "bad implication"):
            verify(start+node(i, 1, 1, z, 1, 0))

    def test_local_separation(self):
        pairs = ((439, 491, 3, 7), (479, 531, 3, 8), (143, 408, 5, 13))
        candidates = {(i, j) for i, j, _, _ in pairs}
        self.assertEqual(set(survivors(22)), candidates | {(j, i) for i, j in candidates})
        for i, j, width, t in pairs:
            self.assertEqual(jointly(j-i, width) >> ((i-40*t) % 533) & 1, 0)
        seeds = witness(44, 308, 21)
        self.assertEqual(seeds, (0x1604073, 0x1604077))
        for z, p in zip(seeds, (44, 308)):
            for t in range(22):
                a = (p-40*t) % 533
                self.assertEqual(z & 3, B[a-2] | (B[a-1] << 1))
                z = hop(z)
