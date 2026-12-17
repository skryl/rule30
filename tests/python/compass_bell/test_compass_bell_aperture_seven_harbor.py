import unittest

from research.compass_bell.seven_harbor import compass_bell_aperture_seven_harbor as station
from research.compass_bell.seven_well import compass_bell_aperture_seven_well as well


class Stationary(unittest.TestCase):
    def test_columns(self):
        cols = station.columns()
        self.assertEqual(len(cols), 2150)
        for i, col in enumerate(cols[5:-143], start=5):
            other = cols[i+143]
            self.assertEqual(col, (other >> 7) | ((other & 127) << 8))
        for n, bit in ((0, 1), (13, 0), (28, 1)):
            start, line = station.encode(n, bit)
            self.assertEqual(len(line), 22+n-start)
            full = station.before(n, bit, -start+1+station.PERIOD)
            self.assertEqual(full[-station.PERIOD:], station.western(2150)[5:])
            self.assertEqual(full[:1-start][::-1], line[:1-start])

    def test_untimed_alarms(self):
        for n in (0, 1, 13, 80, 500):
            for bit in (0, 1):
                a, p = station.replay("0"*101, bit, n)
                self.assertEqual(p, tuple(bit ^ (i & 1) for i in range(101)))
                self.assertEqual(a, tuple(range(n+37-15*bit, n+9+15*101, 30)))

    def test_one_edit(self):
        for i in range(40):
            a, p = station.replay("0"*i+"1"+"0"*(40-i), bit=0, delay=22)
            self.assertEqual(p, tuple((j & 1) ^ (i < j) for j in range(41)))
            self.assertEqual(a, tuple(44+15*j for j in range(41) if p[j]))

    def test_actual_tickets(self):
        for bit in (0, 1):
            mask = "0101010010"
            a, p = station.replay(mask, bit, 17)
            y = well.replay(mask, "X", bit)
            self.assertEqual(p, tuple(z.phase for z in y))
            self.assertEqual(a, tuple(39+15*i for i, z in enumerate(y) if z.phase))


if __name__ == "__main__":
    unittest.main()
