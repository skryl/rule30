"""Dual open eastern admission and unedited reversible return examples."""
import unittest

from research.penta_toll_east.duet.penta_toll_east_duet import PACKETS, PATCHES, PERIOD, replay, seed


class DuetTest(unittest.TestCase):
    def test_all_guarded_pairs_unedited(self):
        cases = (("guard", 0), ("guard1", 2), ("guard", 1), ("guard", 2))
        for payload, (patch, state) in enumerate(cases):
            with self.subTest(payload=payload):
                r = replay(state, PATCHES[patch])
                self.assertNotEqual(r.raw[0][2], r.raw[0][3])
                self.assertEqual(r.raw[0][:2], f"{payload:02b}"[::-1])
                self.assertEqual(r.states, (state, payload))

    def test_diagnostic_pins(self):
        for n in range(4):
            flips = tuple((69108, 168+k) for k in range(2) if n >> k & 1)
            self.assertEqual(replay(0, PATCHES["guard"], flips=flips).states, (0, n))
        later = replay(0, PATCHES["guard"], flips=((69116, 165),))
        self.assertEqual(later.states, (0, 2))

    def test_first_return_permutations(self):
        for name, result in (("identity", (0, 1, 2, 3)), ("swap", (0, 2, 1, 3)),
                             ("xor4", (0, 3, 2, 1)), ("xor5", (0, 1, 3, 2))):
            with self.subTest(name=name):
                patch = PATCHES[name]
                rows = [seed(s, patch) for s in range(4)]
                self.assertEqual(len({(r.start, r.data[:-8-len(patch)]) for r in rows}), 1)
                self.assertEqual({r.data[-len(patch):] for r in rows}, {patch})
                self.assertEqual(tuple(replay(s, patch).states[1] for s in range(4)), result)

    def test_two_register_returns(self):
        patch = PATCHES["double"]
        states = [replay(s, patch, turns=2).states for s in range(4)]
        self.assertEqual(states, [(0, 0, 0), (1, 2, 1), (2, 1, 3), (3, 3, 2)])
        for j, target in ((4, 2), (5, 1)):
            r = replay(0, patch, turns=2, flips=((PERIOD, j),))
            self.assertEqual(r.states[-1], target)
        for replacement, target in enumerate((0, 3, 0, 2)):
            difference = PACKETS[0] ^ PACKETS[replacement]
            changes = tuple((PERIOD, j) for j in range(8) if difference >> j & 1)
            r = replay(0, patch, turns=2, flips=changes)
            self.assertEqual(r.states[-1], target)

    def test_no_implicit_repetition(self):
        r = replay(0, PATCHES["identity"], turns=2)
        self.assertEqual(r.states, (0, 0, 2))


if __name__ == "__main__":
    unittest.main()
