from pathlib import Path
import unittest

from research.canal.ancestry.canal_ancestry import certificate, clock, levels, origins, replay, tick


class TestAncestry(unittest.TestCase):
    def test_against_forward_evolution(self):
        for p in range(13):
            for m in range(5):
                for wait in range(4):
                    cases = [set() for _ in range(1 << m)]
                    for z in range(1 << (m+wait)):
                        w = z
                        for t in range(p-wait, p):
                            if not clock(t) and w & 1:
                                break
                            w = tick(w, clock(t))
                        else:
                            cases[w % (1 << m)].add(z)
                    for w, expected in enumerate(cases):
                        self.assertEqual(origins(p, m, w, wait), expected)

    def test_synchronization(self):
        text = (Path(__file__).resolve().parents[1] / "Rule30" /
                "CanalAncestryDepth.lean").read_text()
        self.assertIn("\n".join(certificate()), text)
        late = {(p, w) for p, row in enumerate(levels()) if not clock(p)
                for w, k in enumerate(row) if w & 1 and k == 16}
        self.assertEqual(late, {(11, w) for w in (3, 11, 19, 27)})
        self.assertFalse(origins(0, 1, 1, 16))
        choices = origins(0, 1, 1, 15)
        self.assertEqual(len(choices), 96)
        self.assertIn(0x4592, choices)
        replay(0, 1, 1, 15, 0x4592, "0111")

    def test_first_excluded_widths(self):
        for p, n, w, wait in ((4, 17, 0xd0c7, 3), (6, 7, 0x3c, 1),
                              (12, 10, 0x133, 1)):
            self.assertFalse(origins(p, n, w, wait))
            self.assertTrue(origins(p, n-1, w % (1 << (n-1)), wait))

    def test_primed(self):
        for bit in (0, 1):
            word = 0x1810d0c7 | bit << 30
            seed = 0x117f904be | bit << 29
            choices = origins(4, 31, word, 2)
            self.assertEqual(len(choices), 16)
            self.assertIn(seed, choices)
            for z in choices:
                replay(4, 31, word, 2, z)
            replay(4, 31, word, 2, seed, "10110", "python")
