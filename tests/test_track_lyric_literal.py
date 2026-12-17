import unittest
from itertools import product

from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import PACKETS, bits
from research.track_lyric.interval.track_lyric_interval import PROGRAM, audit, regenerated
from research.track_lyric.interval.track_lyric_literal import B, PLATE, commands, mask, probes, trace
from research.track.signal.track_signal import encode


class Literal(unittest.TestCase):
    def test_mask(self):
        self.assertEqual([i for i in range(128) if mask(i)], [16, 48, 80, 112])
        self.assertEqual(probes()[0], (70597, -881, 1))
        self.assertEqual(probes()[1], (71001, -881, 1))
        self.assertEqual(probes()[-1], (187343, -881, 1))
        self.assertEqual(len(probes()), 18)

    def test_packet(self):
        for n in range(1, 8):
            for raw in product("01", repeat=n):
                word = "".join(raw)
                tape, code = commands(word)
                self.assertEqual(tape, encode(word))
                self.assertEqual(code, tape[1:]+"E")
                slots = tuple(trace(word, len(tape)+4))
                self.assertEqual("".join(slot.command for slot in slots), code+"R"*4)
                self.assertTrue(all(a.after == b.packet for a, b in zip(slots, slots[1:])))
                for k, (phase, queue) in enumerate(PROGRAM.states(tape, len(tape))):
                    suffix = queue[len(tape)-k:]
                    if k == len(tape):
                        self.assertEqual(slots[k].pulse, "1" in suffix[26::48])
                        break
                    packet = bits(PACKETS[slots[k].packet], 8)
                    self.assertEqual(phase, k % 8)
                    self.assertEqual(packet[7], queue[0])
                    self.assertEqual(packet[2] == "0", "1" in suffix[26::48])
                self.assertFalse(any(s.pulse for s in slots[:len(tape)]))
                self.assertTrue(all(s.pulse == ("0" in word[2::4]) for s in slots[len(tape):]))

    def test_active_pairs(self):
        for n in range(1, 6):
            for selected in product("01", repeat=n):
                word = "".join("01"+b+"0" for b in selected)+"1"
                slots = tuple(trace(word))
                result, positive = audit(word)
                self.assertEqual(result.first is not None, positive)
                self.assertEqual(slots[-1].pulse, positive)
                for i, r in enumerate(regenerated(word)):
                    k = 32*i+16
                    self.assertEqual(bits(PACKETS[slots[k].packet], 8)[7], r.phase4)
                    self.assertEqual(bits(PACKETS[slots[k+1].packet], 8)[7], r.phase5)

    def test_dates(self):
        for w, expected in (("00000", [21041057, 21565345, 22089633]), ("00100", [])):
            self.assertEqual([B*k+PLATE for k, s in enumerate(trace(w, 43)) if s.pulse],
                             expected)

    def test_alias(self):
        a = tuple(t.pulse for t in trace("0"*10+"1"+"0"*14, 260))
        b = tuple(t.pulse for t in trace("0"*25, 260))
        self.assertEqual(a, b)
        self.assertEqual(a, (False,)*200+(True,)*60)

    def test_errors(self):
        for w in ("", "000x"):
            with self.assertRaises(ValueError):
                tuple(trace(w))
        with self.assertRaises(ValueError):
            tuple(trace("00000", 0))


if __name__ == "__main__":
    unittest.main()
