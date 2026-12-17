import unittest

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import track
from research.moving_reel.gauge.moving_reel_gauge import encode, replay
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import words


class GaugeTests(unittest.TestCase):
    def test_loads(self):
        for bits in words(3):
            _, hit, markers = replay(bits, "python")
            self.assertEqual(hit, None if "1" in bits else 143*len(bits)+163)
            self.assertEqual(markers, "".join(str(int("1" in bits[:k])) for k in range(len(bits)+1)))

    def test_launch(self):
        for bits in ("", "1", "11", "00001"):
            t = 143*len(bits)+132
            row = encode(bits)
            _, frames = sample(row, [(t, -50, 56), (t, 9, 1)], "python")
            self.assertEqual(int(frames[0][::-1], 2), 0x99017b8287394a)
            self.assertEqual(frames[1], str(int("1" in bits)))
            self.assertEqual(first(row, "0011", t+100, "python", site=-2)[1], None if bits else 163)

    def test_veto(self):
        for n in range(5):
            row = encode('0'*n)
            arrival = 143*n+132
            self.assertIsNone(first(row, '0011', arrival+300, 'python', site=-2, flip=(arrival, 9))[1])

    def test_full(self):
        for bits in ("000", "101", "110"):
            self.assertEqual(replay(bits), replay(bits, full=True))

    def test_substitution(self):
        machine = track("01101")
        for data in words(4):
            _, result = machine.replay(1, data)
            _, report, _ = replay(data[1::2])
            self.assertEqual(report is None, "1" in result)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_returns(self):
        self.assertEqual(replay("0"*49)[1], 7170)
        self.assertEqual(replay("1"*49)[1:], (None, "0"+"1"*49))

    def test_reject(self):
        with self.assertRaises(ValueError):
            encode("abc")
