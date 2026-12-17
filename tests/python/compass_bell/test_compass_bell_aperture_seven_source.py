from importlib.util import find_spec
from unittest import TestCase, skipUnless

from research.compass_bell.seven_source.compass_bell_aperture_seven_source import (
    ALPHABET, BASE, MARK, SIZE, delta, frame, initial, replay, rule, scan, token,
)


class TestBellApertureSevenSource(TestCase):
    def test_program(self):
        self.assertEqual((BASE, SIZE, MARK), (423, 3384, 4))
        self.assertEqual(len(set(ALPHABET)), BASE)
        for j, a in enumerate(ALPHABET):
            bits = token(a)
            self.assertEqual(bits.count(b"\1"), 1)
            self.assertEqual(bits[j], 1)
            self.assertEqual(len(bits), SIZE+BASE*delta(a))
        self.assertEqual(max(len(rule(i)) for i in range(SIZE)), 33840)

    def test_binary(self):
        n, data = initial([1, 1, 1, 1, 1])
        bits = frame(n, 0, data)
        phase = 0
        for _ in range(3):
            expected = []
            for j, x in enumerate(bits):
                if x:
                    self.assertNotEqual((phase+j) % SIZE, MARK)
                    expected.append(rule((phase+j) % SIZE))
            after, new_phase, length = scan(bits, phase)
            self.assertEqual(after, b"".join(expected))
            self.assertEqual(length, len(bits))
            self.assertEqual(new_phase, (phase+len(bits)) % SIZE)
            bits, phase = after, new_phase

    def test_first_mark(self):
        r = replay(2, backend="python")
        self.assertEqual((r.initial_length, r.marked, r.scans, r.bit_steps),
                         (338400, True, 189, 56698924))
        r = replay(31, 2, "python")
        self.assertEqual((r.initial_length, r.marked, r.scans, r.bit_steps),
                         (348552, False, 570, 263830176))

    @skipUnless(find_spec("numpy"), "compressed replay uses NumPy")
    def test_generated_mark(self):
        for payload in (2, 31):
            self.assertEqual(replay(payload, 2), replay(payload, 2, compressed=True))
        r = replay(31, 8, compressed=True)
        self.assertEqual((r.initial_length, r.marked, r.scans, r.bit_steps),
                         (348552, True, 48936, 918747110236))
