from itertools import product
from unittest import TestCase

from research.compass.borrow import compass_borrow as borrow
from research.compass.borrow.compass_borrow import CELLS, MARKER, SEED, State
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class TestCompassBorrow(TestCase):
    def test_program(self):
        self.assertEqual(borrow.discover(), borrow.PROGRAM)
        self.assertTrue(borrow.supports(borrow.PROGRAM))
        self.assertEqual(int(SEED.data[::-1], 2), 0x258e30080000a7)
        self.assertEqual(SEED.data[:9], MARKER)
        self.assertEqual(len(SEED.left), 155)

    def test_ports(self):
        for a, p, aux in product(range(4), range(2), range(2)):
            s = State(a, p)
            row = Row(str(aux)+s.port()+CELLS, 21, left="1011000")
            windows = []
            for n in range(17):
                t = 64*n
                windows.extend([(t, t+22, 32), (t+23, t+44, 1),
                                (t+47, t+69, 3), (t+48, t+70, 1)])
            _, values = sample(row, windows)
            b = p+2*(1-int(values[1]))
            s = State(a, b)
            for n in range(17):
                word, q, gate, written = values[4*n:4*n+4]
                self.assertEqual(word, s.port()+CELLS)
                self.assertEqual(1-int(q), s.b//2 % 2)
                self.assertEqual(gate, f"{s.b % 2}0{int(s.a == 0)}")
                s = s.advance()
                self.assertEqual(int(written), s.b % 2)
            self.assertNotEqual(values[1], values[33])
            self.assertEqual(values[:4], values[-4:])

    def test_edits(self):
        # Intervene only on copies, after the indicated tick's samples.
        for a, p, aux in product(range(4), range(2), range(2)):
            row = Row(str(aux)+State(a, p).port()+CELLS, 21)
            dates = [47, 48, 64, 87, 111, 112, 128, 175, 176, 512, 1024]
            windows = [(t, t+21, 6) for t in dates]
            _, raw = sample(row, windows)
            _, flag = sample(row, windows, flip=(47, 71))
            _, parity = sample(row, windows, flip=(48, 70))
            for k in (1, 2):
                self.assertNotEqual(raw[k][1], flag[k][1])
                self.assertEqual(raw[k][4:], flag[k][4:])
            self.assertNotEqual(raw[3][0], parity[3][0])
            for i in range(2, len(dates)):
                self.assertNotEqual(raw[i][1], parity[i][1])
                self.assertEqual(raw[i][2:], parity[i][2:])

    def test_patches(self):
        self.assertEqual(borrow.install(State(0, 0)), SEED)
        self.assertEqual(borrow.install(State(1, 0), "python"), borrow.install(State(1, 0)))
        for a, b in product(range(4), range(-2, 3)):
            s = State(a, b)
            old = borrow.install(s)
            new = borrow.install(s.advance())
            start = min(old.start-64, new.start)-len(SEED.left)
            stop = new.start+len(new.data)+20
            _, (physical,) = sample(old, [(64, start, stop-start)])
            self.assertEqual(physical, cone(new, start, stop))

    def test_reader(self):
        for reader in borrow.calibrate(8):
            self.assertEqual(reader.indices[:7], (0, 1, 3, 7, 9, 10, 13))
            for b, (raw, serial) in enumerate(zip(reader.raw, reader.serial)):
                for w in range(1, 9):
                    self.assertEqual(reader.read(raw[:w]), b % (1 << w))
                    self.assertEqual(reader.read(serial[:w], serial=True), b % (1 << w))

    def test_full_runs(self):
        for a, b in product(range(4), (-3, 0, 3)):
            hits, records = borrow.replay(State(a, b), 16, 8)
            self.assertEqual(hits, [] if b < 0 else [64*(4*b+a)])
            self.assertEqual(records[-1][1], State(a, b-4))
            for n, (_, s, flag, raw, serial) in enumerate(records[:-1]):
                self.assertEqual(flag, int(n % 4 == a))
                self.assertEqual(s.b-flag, records[n+1][1].b)
                self.assertEqual(raw[0], serial[0])

    def test_errors(self):
        with self.assertRaises(ValueError):
            State(4, 0)
        with self.assertRaises(ValueError):
            borrow.calibrate(0)
        with self.assertRaises(ValueError):
            borrow.replay(State(1, 0), -1)
