import unittest
from random import Random

from research.double_relay_bobbin_track.stride.double_relay_bobbin_track_stride import check, date, install, trial
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay


class Stride(unittest.TestCase):
    def test_dates(self):
        self.assertEqual([date(5, 5, i) for i in range(8)],
                         [170, 202, 234, 266, 298, 330, 362, 394])
        self.assertEqual(check('0', '00000').digits, '7')
        with self.assertRaises(ValueError):
            date(1, 0, 0)
        with self.assertRaises(ValueError):
            trial("00101")
        with self.assertRaises(ValueError):
            check("00x", "01")

    def test_scope(self):
        q = check('00100', '00100', 1152)
        self.assertIsNone(q.empty)
        self.assertEqual(q.digits[:30], '101061'*5)
        # An arbitrary binary input may halt without taking the compiled terminal path.
        r = check('00100', '1')
        self.assertEqual((r.empty, r.digits), (72, '44'))
        self.assertEqual([i for i in replay('00001', '00100').highs if i%8 == 5], [109, 309])

    def test_sweeps(self):
        rng = Random(72830)
        for _ in range(240):
            def bits():
                return ''.join(rng.choice('01') for _ in range(rng.randrange(1, 13)))
            check(bits(), bits(), rng.randrange(300, 1201))

    def test_boards(self):
        rng = Random(904)
        self.assertEqual(install(0) ^ install(1), 1 << 12)
        for r in range(5):
            q = 1 << r
            for b in range(2):
                w = list(rng.choice('01') for _ in range(5*q))
                w[::q] = f"00{b}00"
                for shift, backend in ((0, "auto"), (1, "python")):
                    src, row = trial("".join(w), shift, backend=backend)
                    self.assertEqual(src.empty, 200*q + 224*b)
                    self.assertEqual(src.charges, 7*b)
                    self.assertEqual(src.digits, "00104507" if b else "7")
                    self.assertEqual(row.first_00_end, 303 + 209*b + 286*shift)
                    self.assertEqual(row.codes, "0404000614040400540400067" if b else "040067")
