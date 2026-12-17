from itertools import product
from unittest import TestCase

from research.compass_bell.aperture.compass_bell_aperture import BLOCK, LABELS, board, line, listen, rays, replay, socket
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class TestBellAperture(TestCase):
    def test_spacing_nine(self):
        row = board(9, f"{34:06b}"[::-1])
        values = list(row.cone(-1, 1, 11))
        self.assertEqual([t for t, v in enumerate(values) if v[1:] == (0, 0)], [3, 5, 7, 9])
        self.assertEqual("".join(str(v[0]) for v in values), "101111111100")
        self.assertEqual(listen(row, 11)[1], 10)

    def test_block(self):
        row = line(2, "", BLOCK)
        self.assertEqual("".join(str(row[i]) for i in range(-24, 24)), 4*BLOCK)
        self.assertIsNone(listen(row, 500)[1])

    def test_first_delay(self):
        for data, tail in product(words(4), ("0", "011010001")):
            _, original = listen(line(0, data, tail), 100, "python")
            for d in (1, 2, 5):
                _, delayed = listen(line(d, data, tail), 100+30*d)
                self.assertEqual(delayed, original + 30*d if original is not None else None)

    def test_negative_classes(self):
        for s, tail in product(LABELS, ("1", "010011", "001001011010")):
            row = socket(s, tail)
            self.assertEqual(listen(row, 256)[1], 53 if s == 3 else None)
            self.assertEqual(rays(s+13), rays(s, "python"))

    def test_stationary_invariant(self):
        for s, n in zip(LABELS[:-1], (2, 5, 2, 2)):
            row = socket(s, "010101101")
            _, bits = sample(row, [(4*k, 0, 13) for k in range(n, 128)])
            self.assertTrue(all(bit[:2] != "00" for bit in bits))

    def test_raw_and_guarded(self):
        self.assertEqual(replay(10, 500)[1:], replay(10, 500, "python")[1:])

    def test_nor_flight(self):
        from research.compass_bell.aperture.compass_bell_aperture import flight
        for n, pair, tail in product((1, 7, 52), ("00", "01", "10", "11"), ("0", "0011110")):
            expected = 2 + 26*(n+1) if pair == "00" else None
            self.assertEqual(flight(n, pair, tail)[1], expected)

    def test_pointwise_input(self):
        from research.compass_bell.aperture.compass_bell_aperture import encode
        for w in words(5):
            row = encode(w)
            self.assertEqual(len(row.data), 12*(2*len(w)+1))
            defects = [i for i in range(len(row.data)) if str(row[i]) != BLOCK[i % 12]]
            self.assertEqual(defects, [12*(len(w)+1+i)+9 for i, b in enumerate(w) if b == "1"])

    def test_generated_mark(self):
        from research.compass_bell.aperture.compass_bell_aperture import generated
        for w in words(5):
            _, step, alarm = generated(w)
            if "1" in w:
                self.assertEqual(step, 5*len(w)+5*w.index("1")+9)
                self.assertEqual(alarm, 6*step+1)
            else:
                self.assertIsNone(step)
                self.assertIsNone(alarm)
        for w in ("1", "0101", "00001", "000", ""):
            self.assertEqual(generated(w)[1:], generated(w, "python")[1:])
