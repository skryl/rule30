import itertools
import unittest

from research.compass_bell_seven_sound.rivet import compass_bell_aperture_seven_sound_rivet as r


class Rivet(unittest.TestCase):
    def audit(self, initial, pairs, through=144, flip=None):
        seen = r.replay(initial, through, flip)
        expected = []
        first = None
        for i in range((through+1)//26):
            a, b = pairs[i] if i < len(pairs) else (0, 0)
            if flip == 26*i+14:
                a ^= 1
            equal = int(a == b)
            expected.append(r.Contact(26*i+24, 1-b, 0, a, equal))
            if not equal:
                first = 26*i+25
                break
        self.assertEqual(seen.contacts, tuple(expected))
        self.assertEqual(seen.alarm, first)
        self.assertEqual(seen.missing, first)
        self.assertEqual(seen.pulses, tuple(range(12, seen.through+1, 13)))
        return seen

    def test_program(self):
        a, b = r.controls([(1, 1), (0, 1)])
        self.assertEqual(a, 0x266bffe | 0x27ad3d6 << 26)
        self.assertEqual(b, 1 << 24 | 1 << 50)
        self.assertEqual(a, r.controls([(1, 0), (0, 0)])[0])
        self.assertEqual(b, r.controls([(0, 1), (1, 1)])[1])

    def test_all_seams(self):
        pairs = [(1, 1), (1, 1), (0, 0), (1, 1), (0, 1)]
        for z in r.SAFE:
            self.audit(r.board(pairs, seam=z, suffix=f"{z:011b}"*20), pairs)

    def test_three_pairs(self):
        for pairs in itertools.product(itertools.product((0, 1), repeat=2), repeat=3):
            self.audit(r.board(pairs), pairs)

    def test_wide(self):
        pairs = [(1, 1)]*130+[(1, 0)]
        seen = self.audit(r.board(pairs), pairs, through=4000)
        self.assertEqual(seen.alarm, 3405)

    def test_physical_cone(self):
        initial = r.install("1111111000")
        expected = self.audit(initial, r.tests("1111111000"))
        pulses = []
        for t, cells in enumerate(initial.cone(-7, 0, expected.through)):
            if "".join(map(str, cells[:7])) in r.PULSES:
                pulses.append(t)
            self.assertEqual(cells[4:] == (0, 0, 1, 0), t == expected.alarm)
        self.assertEqual(expected.pulses, tuple(pulses))

    def test_actual_pass(self):
        for walk in ("1111111000", "1110000000", "1"*15+"0"*7, "111000", ""):
            initial = r.install(walk)
            tape = r.seed(walk)
            k = max(1, len(walk).bit_length())
            self.assertEqual(len(initial.data), 544+1066*k+len(tape))
            self.assertEqual("".join(str(initial[i+12]) for i in range(len(tape))), tape)
            seen = self.audit(initial, r.tests(walk), through=400)
            _, stage, command = r.source(walk, 5)
            if stage is not None:
                self.assertEqual(seen.alarm, 26*stage+25)
                self.assertEqual(command, {2: 293, 3: 1655}[stage])
            else:
                self.assertIsNone(seen.alarm)

    def test_intervention(self):
        for i, (a, b) in itertools.product((0, 2, 5), itertools.product((0, 1), repeat=2)):
            pairs = [(1, 1)]*i + [(a, b)]
            self.audit(r.board(pairs), pairs, 26*i+25, 26*i+14)

    def test_empty_and_bounds(self):
        self.audit(r.board([]), [], through=260)
        with self.assertRaises(ValueError):
            r.board([(1, 2)])
        with self.assertRaises(ValueError):
            r.board([], seam=0)
        with self.assertRaises(ValueError):
            r.replay(r.board([]), 14, flip=15)
