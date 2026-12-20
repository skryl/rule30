"""Independent raw binary replay and the balanced phase-response basis."""
from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_cut_sensor as sensor
from research.bobbin.logic_return.bobbin_logic_return_fold import drive, sweep


class TestCutSensor(TestCase):
    def test_packets(self):
        for i, j in product(range(5), repeat=2):
            w = sensor.packet(i, j)
            for a, q in product(range(5), repeat=2):
                delta = int(a == i)*((j == q)-((j+1) % 5 == q))
                enter = f'{a}{q}2'
                self.assertEqual(drive(enter, w)[0], f'{a}{q}{(2+delta) % 5}')

    def test_balanced_rows(self):
        for flags in ('0'*25, '1'*25, '10'*12+'1'):
            for a in range(5):
                values = sensor.row(flags, a)
                self.assertEqual(sum(values) % 5, 0)
                for q, v in enumerate(values):
                    bit = flags[a+5*sensor.digit(a, q)]
                    output = (sensor.base(a, q)+sensor.tag(a, q)+v) % 5
                    self.assertIn(output, (0, 2) if bit == '0' else (1, 4))

    def test_quotient(self):
        for n in range(250):
            a, q = n % 5, sensor.second(n % 5, n//5 % 5)
            p, w = 0, '32'*n
            for _ in range(3):
                p, w = sweep(p, w)
            self.assertEqual(p, sensor.base(a, q))

    def test_raw(self):
        for flags in ('0'*25, '1'*25, '0011010100010100010100010'):
            for n in (*range(25), 25, 57, 101, 401):
                states = list(sensor.replay(flags, n))
                self.assertEqual(len(states), 5)
                self.assertEqual(states[-1][1][-3], flags[n % 25])
                self.assertEqual(states[-1][0], sum(len(w) for _, w in states[:-1]))

    def test_bad_flags(self):
        for flags in ('', '0'*24, '0'*24+'x'):
            with self.assertRaises(ValueError):
                sensor.program(flags)
        with self.assertRaises(ValueError):
            sensor.tape('0'*25, -1)
