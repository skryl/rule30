from unittest import TestCase

from research.compass.four.compass_four import WIDTH
from research.compass.four_signed.compass_four_signed import MARKER, install
from research.compass.four_serial.compass_four_serial import BASE, RAILS, Gate, calibrate, replay, screen
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class TestFourSerial(TestCase):
    def test_screen(self):
        self.assertEqual(RAILS[0], cone(BASE, -10, 0))
        windows = [(t, -10, 19) for t in range(501)]
        self.assertFalse(any(map(screen, sample(BASE, windows)[1])))
        # These rows differ before evolution. No interventions during a run.
        for depth in range(1, 101):
            patch = str(1 - BASE[-depth]) + cone(BASE, 1-depth, WIDTH)
            row = Row(patch, -depth, left="000111")
            cells = sample(row, windows[:depth+1])[1]
            self.assertEqual(next(t for t, c in enumerate(cells) if screen(c)),
                             max(0, depth-10))

    def test_words(self):
        r = calibrate(0, 5)
        self.assertEqual(r.delays, (2, 8, 9, 13, 15))
        self.assertEqual(r.depth, 15)
        self.assertEqual(r.gate(), Gate("0", "00", False))
        self.assertEqual(r.gate(serial=True), Gate("1", "10", False))
        for k in range(1, 6):
            for phase in range(1 << k):
                raw = r.raw[phase][:k]
                serial = r.serial[phase][:k]
                self.assertEqual(r.compile(raw), phase)
                self.assertEqual(r.compile(serial, serial=True), phase)
                self.assertEqual(r.unpack(serial), raw)
                self.assertEqual(r.gate().apply(r.raw[phase], r.raw[phase]),
                                 r.raw[(phase+5) % 32][:3])
                self.assertEqual(r.gate(serial=True).apply(r.raw[phase], r.serial[phase]),
                                 r.raw[(phase+5) % 32][:3])
        for phase, (raw, serial) in enumerate(zip(r.raw, r.serial)):
            row = r.load(raw)
            self.assertEqual(r.load(serial, serial=True), row)
            self.assertEqual(cone(row, -200, row.start), cone(BASE, -200, row.start))
            self.assertEqual(cone(row, 0, WIDTH), BASE.data)
            self.assertEqual(replay(r, row, 0), [(0, raw, serial)])
            samples = sample(row, [(t, -10, 19) for t in range(r.depth-9)])[1]
            self.assertEqual(any(map(screen, samples)), phase != 0)

    def test_suffix(self):
        r = calibrate(0, 3)
        for data in ("100", "011"):
            row = r.load(data)
            for tail in ("0", "1", "1110001"):
                records = replay(r, Row(row.data, row.start, left=tail), 8)
                phase = r.compile(data)
                for m, (t, raw, serial) in enumerate(records):
                    self.assertEqual(t, m*r.duration)
                    self.assertEqual(raw, r.raw[(phase+5*m) % 8])
                    self.assertEqual(serial, r.serial[(phase+5*m) % 8])
                self.assertEqual(len(set(c for _, c, _ in records)), 8)

    def test_handoff(self):
        r = calibrate(0, 5)
        s = calibrate(2, 3)
        self.assertEqual(r.delays[2:], s.delays)
        for row in (BASE, r.load(r.raw[12])):
            lower = replay(r, row, 12)
            upper = replay(s, row, 3)
            for m, (t, raw, serial) in enumerate(upper):
                tick, words, bits = lower[4*m]
                self.assertEqual(tick, t)
                self.assertEqual(words[:2], lower[0][1][:2])
                self.assertEqual(words[2:], raw)
                self.assertEqual(bits[2:], serial)
                if m:
                    prior = upper[m-1][1]
                    self.assertNotEqual(prior[0], raw[0])
                    self.assertEqual(prior[1] != raw[1], prior[0] == s.gate().select)

    def test_signed(self):
        r = calibrate(0, 5)
        for z in (-1, 0, 1, 8):
            row = install(3, 4*z)
            center = 8192*z
            _, bits = sample(row, [(d, center, 1) for d in r.delays])
            self.assertEqual(r.compile("".join(bits), serial=True), z % 32)
            _, blocks = sample(row, [(t, center-10, 19) for t in range(6)])
            first = next((t for t, c in enumerate(blocks) if screen(c)), None)
            self.assertEqual(first, {-1: 0, 0: None, 1: 0, 8: 3}[z])
            _, words = sample(row, [(t, 0, 9) for t in range(8193)])
            self.assertEqual([t for t, word in enumerate(words) if word == MARKER],
                             [-center] if z <= 0 else [])

    def test_rejections(self):
        r = calibrate(0, 1)
        for data in ("", "11", "2"):
            with self.assertRaises(ValueError):
                r.load(data)
        with self.assertRaises(ValueError):
            r.gate()
        with self.assertRaises(ValueError):
            replay(r, BASE, -1)
        with self.assertRaises(ValueError):
            calibrate(-1)
        with self.assertRaises(ValueError):
            screen("0"*18)
