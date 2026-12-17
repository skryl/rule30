from itertools import product
import unittest

from research.compass_bell_seven_sound.rivet_octave.compass_bell_aperture_seven_sound_rivet_octave import (
    PROGRAM, batch, board, date, decide_at, first, place, replay, start, stop, word,
)


class Octave(unittest.TestCase):
    def check(self, bits):
        m = len(bits)
        n = bits.count("1")
        out = replay(board(bits), m)
        source = list(PROGRAM.states(word(bits), out.slots[-1].command))
        for j, slot in enumerate(out.slots):
            self.assertEqual(slot.tick, date(m, j))
            self.assertEqual(slot.tape, source[slot.command][1])
            if j:
                prev = out.slots[j-1]
                self.assertLess(prev.tick, slot.tick)
                self.assertEqual(slot.command, prev.command+prev.active)
        self.assertEqual(out.slots[start(m)].tape, "".join(d+"0"*7 for d in bits)+"01")
        self.assertEqual(out.slots[batch(m)].tape, "0"*(4*n)+"1")
        self.assertEqual(sum(not s.active for s in out.slots), 4*(m-n))
        self.assertEqual(out.slots[stop(m)].command, batch(m)+4*n)
        self.assertEqual(out.slots[stop(m)].tape, "1")
        self.assertEqual(out.slots[stop(m)+1].tape, str(out.singleton))
        self.assertEqual(out.slots[stop(m)+2].tick, first(m))
        self.assertEqual(first(m), 10261+3120*m)
        self.assertEqual(out.singleton, 1-n%2)
        self.assertEqual(out.submitted, n%2)
        self.assertEqual(len(out.probes), m)
        for i, p in enumerate(out.probes):
            self.assertEqual((p.tick, p.site), (start(m)+8*i, place(m, i)-2))
            self.assertEqual(p.bit, int(bits[i]))
            self.assertEqual(str(p.bit), source[p.tick][1][0])
            self.assertEqual(p.flag, 1-p.bit)
            self.assertEqual(p.output, "0000"*p.bit)
            self.assertEqual(p.prior, 1-bits[:i].count("1")%2)
            self.assertEqual(p.result, p.prior ^ p.bit)
        self.assertEqual(out.clock.horizontal, first(m) if n%2 else None)
        self.assertEqual(out.clock.vertical, first(m)+19 if n%2 else None)
        self.assertEqual(out.clock.highs, tuple(range(4, first(m) if n%2 else first(m)+33, 13)))
        if n%2:
            self.assertEqual(out.slots[-1].tape, "")
            self.assertEqual(len(out.slots), stop(m)+3)
            self.assertEqual(out.slots[-1].command, batch(m)+4*n+2)
        else:
            self.assertEqual(out.slots[stop(m)+2].tape, "00000001")
            self.assertEqual(out.slots[stop(m)+10].tape, "00000001")

    def test_displays(self):
        for m in range(3):
            for bits in product("01", repeat=m):
                self.check("".join(bits))
        self.check("100")
        self.check("101")

    def test_essential(self):
        for bits in ("101", "111"):
            m = len(bits)
            prepared = board(bits)
            r = bits.count("1")%2
            for i in range(m+1):
                out = replay(prepared, m, edit=i)
                self.assertEqual(out.singleton, r)
                self.assertEqual(out.submitted, 1-r)
                self.assertEqual(out.clock.horizontal, None if r else first(m))
                self.assertEqual(out.clock.vertical, None if r else first(m)+19)
                self.assertEqual(out.slots, ())
                for j, p in enumerate(out.probes):
                    self.assertEqual(p.bit, int(bits[j]) ^ (i == j))

    def test_schedule(self):
        for m in (0, 1, 4, 37, 160):
            times = [date(m, j) for j in range(stop(m)+23)]
            self.assertEqual(times, sorted(set(times)))
            self.assertEqual(date(m, stop(m)+1), decide_at(m))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            board("102")
        with self.assertRaises(ValueError):
            replay(board("0"), 1, edit=2)
        with self.assertRaises(ValueError):
            replay(board(""), 0, through=2)
