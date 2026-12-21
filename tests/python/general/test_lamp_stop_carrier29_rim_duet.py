from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet as d
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Duet(TestCase):
    def test_loader(self):
        a, j = d.layout("101")
        b, k = d.layout("010")
        self.assertEqual(j, k)
        self.assertEqual(a.data[:9728], b.data[:9728])
        self.assertEqual((a.left, a.right), ("0", b.right))
        with self.assertRaises(ValueError):
            d.layout("1", 0, alarm=True)
        with self.assertRaises(ValueError):
            d.layout("1", state=d.State(1, 4))
        with self.assertRaises(ValueError):
            d.observe("1", edit=(0, 11))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_branch(self):
        for k, mode in ((15, "B"), (16, "A"), (17, "C"), (18, "C")):
            state = d.State(k%2, k%4)
            out = d.observe("1"*k, 0, state)
            self.assertEqual((out.lag, out.mode), (4, mode))
            h, p = state
            self.assertEqual(out.rounds, (state, (1-h, (p+1-2*h)%4)))
            h, p = out.rounds[-1]
            expected = {"A": p+3+2*h, "B": 1-p+2*h, "C": p+2+2*h}[mode]
            self.assertEqual(out.terminal[44], (1-h, expected%4))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_earlier_flag(self):
        v = "1"*32
        natural = d.observe(v)
        changed = d.observe(v, edit=(464, 8))
        self.assertEqual(natural.rounds, ((1, 1), (0, 0), (1, 1)))
        self.assertEqual(changed.rounds, ((1, 1), (0, 0), (0, 3)))
        self.assertEqual((changed.mode, changed.lag), ("C", natural.lag))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_late_flag(self):
        for flag in (0, 1):
            for pair in range(4):
                seed = d.State(flag, pair)
                a = d.observe("0", state=seed).terminal
                b = d.observe("0", state=seed, edit=(12, 8)).terminal
                self.assertEqual(a[12], b[12])
                self.assertNotEqual(a[21].pair, b[21].pair)
                self.assertEqual(a[24].pair, b[24].pair)
                self.assertEqual((a[40].pair+2)%4, b[40].pair)
                self.assertEqual(a[44].pair, b[44].pair)

    @skipUnless(EXE.is_file() and PIN.is_file() and environ.get("RULE30_DUET_DOCK"),
                "set RULE30_DUET_DOCK=1 for the million-tick native runs")
    def test_fixed_detector(self):
        for bit in ("0", "1"):
            plain = d.observe(bit*16, alarm=True)
            edit = d.observe(bit*16, alarm=True, edit=(8, 10))
            self.assertEqual(plain.probe, int(bit))
            self.assertEqual(plain.hits, () if bit == "1" else (plain.alarm_date,))
            self.assertEqual(edit.hits, () if bit == "0" else (plain.alarm_date,))
            self.assertEqual(edit.lag, plain.lag)
            self.assertEqual(edit.terminal[44].pair, plain.terminal[44].pair ^ 2)


if __name__ == "__main__":
    main()
