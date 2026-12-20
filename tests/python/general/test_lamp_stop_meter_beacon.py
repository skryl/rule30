import unittest

from research.general.lamp_stop import meter_beacon as m
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class MeterBeacon(unittest.TestCase):
    def test_independent_literal_pins(self):
        base = m.wire("")
        for bits in words(5):
            with self.subTest(bits=bits):
                row = m.wire(bits)
                self.assertEqual([j for j in range(-40, 180) if row[j] != base[j]],
                                 [8+20*k for k, b in enumerate(bits) if b == "1"])
                _, hit, raw = m.listen(row, 170, backend="python")
                if "1" in bits:
                    tick = 12+30*bits.index("1")
                    self.assertEqual(hit, (tick, 0))
                else:
                    tick = 171
                    self.assertIsNone(hit)
                self.assertEqual(raw[:tick], (m.CLOCK*6)[:tick])

    def test_empty(self):
        for bit in (0, 1):
            answer = m.execute((), bit, backend="python")
            self.assertEqual(answer[1:], (42+10*bit, bit, 0))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the longer arithmetic test")
    def test_charge_and_contact(self):
        ops = ("00+", "P")
        a, b = (m.loaded(ops, bit) for bit in (0, 1))
        self.assertEqual([a.start+i for i, (p, q) in enumerate(zip(a.data, b.data, strict=True))
                          if p != q], [m.geometry(ops).stand-9])
        for bit in (0, 1):
            row = m.loaded(ops, bit)
            layout = m.geometry(ops)
            tick = layout.date(0, bit)
            _, hit, raw = m.listen(row, tick)
            self.assertEqual(hit, (tick, bit))
            self.assertEqual(raw[:tick], (m.CLOCK*(tick//30+1))[:tick])

    def test_one_pin_edit(self):
        self.assertEqual(m.listen(m.wire("00101"), 140, backend="python")[1], (72, 0))
        self.assertEqual(m.listen(m.wire("00101"), 140, backend="python", flip=(0, 48))[1],
                         (132, 0))


if __name__ == "__main__":
    unittest.main()
