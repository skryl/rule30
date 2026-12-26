from dataclasses import replace
from random import Random
from unittest import TestCase, skipUnless

from research.general.complexity import addressed, binary, race
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row


class RaceTest(TestCase):
    def test_large_tables(self):
        rng = Random(10985)
        for source in (addressed.high([1], [[("NAND", 0, 0)]]*47, 0),
                       addressed.low("x", [("exists", str(j)) for j in range(47)])):
            cmd = binary.compile_table(source)
            r = race.Race(cmd)
            l = r.layout
            self.assertEqual(r.length, len(cmd.layers)+18)
            self.assertEqual(l.edge-l.anchor-10985, 65590+672*l.epochs)
            self.assertLess(l.edge, 1 << r.length)
            for j in [0, cmd.size//2, cmd.size-1]+[rng.randrange(cmd.size) for _ in range(32)]:
                word = binary.finger.BLOCKS[cmd.at(j)]
                for i in (0, 6554, 6555, 6556, 9585, rng.randrange(9586)):
                    self.assertEqual(r.at(36+j*9586+i), int(word[i]))
            for i in (0, 1, 755, len(l.short)//2, len(l.short)-1):
                self.assertEqual(r.at(l.limits[2]+i), int(l.short[i]))
            for i in (l.limits[3], l.edge-1, rng.randrange(l.limits[3], l.edge)):
                self.assertEqual(r.at(i), int(binary.finger.PHASE[0][(i-l.wall-18844) % 14]))
            self.assertEqual([r.at(i) for i in (l.edge, l.edge+1, (1 << r.length)-1)], [1, 0, 0])

    def test_short(self):
        for m in range(5):
            for low in (False, True):
                cmd = binary.Bits(low, (((0, 1), (1, 0)),)*m, (0, 1))
                r = race.Race(cmd)
                panel = binary.alarm.station(1 << m).load("".join(map(str, cmd.stream())))
                for limit in (*r.layout.limits, 6591):
                    for i in range(limit-2, limit+3):
                        expected = 1 if i == len(panel.data) else panel[r.layout.anchor-i-binary.alarm.LEFT]
                        self.assertEqual(r.at(i), expected)
                self.assertRaises(IndexError, r.at, -1)
                self.assertRaises(IndexError, r.at, 1 << r.length)

    def test_recognition(self):
        self.assertEqual(race.evaluate(binary.Bits(True, (), (0,))), 0)
        for low in (False, True):
            r = race.Race(binary.Bits(low, (), (0,)))
            raw = r.tables()
            self.assertEqual(race.evaluate(raw), 1)
            self.assertEqual(race.evaluate(replace(raw, output=(1,)*len(raw.output))), 0)
            w = race.install(raw)
            p = binary.alarm.station(1).blank
            self.assertEqual(w.data, ("1"+p.data).rjust(raw.size, "0"))
            self.assertEqual(w.start+raw.size, p.start+len(p.data)+binary.alarm.LEFT)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_physical(self):
        for b, t in ((0, 142702), (1, 142870)):
            p = binary.alarm.station(4).load(f"0{b}00")
            data = ("1"+p.data).rjust(1 << 20, "0")
            w = Row(data, p.start+len(p.data)+binary.alarm.LEFT-len(data))
            self.assertEqual(race.scan(w)[1:], (t, str(b)+binary.alarm.BELL, 1-b))
