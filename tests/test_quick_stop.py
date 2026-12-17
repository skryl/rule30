import unittest
from itertools import product

from research.compass_queue.flare_grove.compass_queue_flare_grove import plan
from research.quick_stop.overview.quick_stop import (EARLY, RHYTHM, SEED, TAIL, choices, cover, encode,
                        fifth, install, raw, replay, trial_bits, validate, verify)
from research.general.rule30.rule30 import Row


class StopClock(unittest.TestCase):
    def test_certificates(self):
        validate()
        self.assertEqual(len(cover(False)[0][1]), 28)
        self.assertEqual(len(cover(True)[0][1]), 12)
        self.assertEqual(len(choices()), 35)
        self.assertEqual(len(fifth(True, False)[1]), 22)

    def test_installation(self):
        for flags in ("0", "11", "0010", "11010011"):
            x = install(flags)
            size = len(flags)
            width = 5+286*(plan(size)+size)
            self.assertEqual(x.start, 1-width)
            self.assertEqual(len(x.data), width+35+3*size)
            self.assertEqual((len(x.left), x.right), (143, "0"))
            self.assertEqual("".join(str(x[-width-j]) for j in range(143)), TAIL)
            self.assertEqual(sum(x[i+1] << i for i in range(35)), SEED)
            self.assertEqual(x[35+3*size], 1)
            self.assertEqual(x[36+3*size], 0)

    def test_marked_after_complete_copies(self):
        self.assertEqual(trial_bits("0011", 2), "0"*44+"0011"+"00")
        r = replay("0011", edits=True)
        self.assertEqual(r.marks, (281, 287))
        self.assertEqual(r.alarms, (1027, 1050))
        self.assertEqual(r.first_miss, 1031)
        self.assertEqual(r.edits, 4)
        self.assertEqual(replay("0000", edits=True).alarms, ())

    def test_ordinary_light_cone(self):
        x = install("1")
        observed = ["".join(map(str, row)) for row in x.cone(0, 5, 109)]
        self.assertEqual(raw(x, 5, "python")[1], observed)
        marks, alarms, first = verify("00010", observed)
        self.assertEqual((marks, alarms, first), ((23,), (81,), 85))
        self.assertEqual("".join(row[5] for row in observed[83:86]), "000")

    def test_unbounded_wait_sample(self):
        x = encode("")
        rows = raw(x, 100)[1]
        self.assertEqual("".join(z[5] for z in rows), RHYTHM*200)
        self.assertEqual("".join(z[3] for z in rows), EARLY*200)
        self.assertEqual(verify("0"*100, rows), ((), (), None))

    def test_free_suffix(self):
        for bits in ("001100", "100110", "111111", "000000"):
            x = encode(bits)
            y = Row(x.data[:36-x.start]+"10101011", x.start, x.left, "1110")
            self.assertEqual(verify(bits, raw(y, len(bits))[1]),
                             verify(bits, raw(x, len(bits))[1]))

    def test_every_slot_and_flip(self):
        for n in (1, 2, 4):
            for word in product("01", repeat=n):
                r = replay("".join(word), edits=True)
                self.assertEqual(len(r.alarms), word.count("1"))
                self.assertEqual(r.edits, n)

    def test_invalid(self):
        for flags in ("", "01a1", "100"):
            with self.assertRaises(ValueError):
                install(flags)
        with self.assertRaises(ValueError):
            replay("1", extra=-1)


if __name__ == "__main__":
    unittest.main()
