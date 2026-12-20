import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo_switch as switch
from research.general.orbits.orbits import EXE


class EchoSwitchTest(unittest.TestCase):
    def test_live_clamp(self):
        payload = "001001" * 23
        for h in (0, 1, 6):
            for b in (0, 1):
                r = switch.replay(h, 5, b, payload=payload)
                self.assertEqual(r.probes, str(int(h > 0))*5)
                self.assertEqual(r.pin, b ^ (h == 0))
                self.assertEqual(r.report, int(h > 0))
                self.assertEqual(r.count, min(2*h, 1) if b else 2*h)
                self.assertEqual(r.marker, "O3" if b and not h else "F")
                self.assertEqual(r.payload, payload)
                if EXE.is_file():
                    self.assertNotEqual(r.engine, "python")

    def test_single_pin_intervention(self):
        for b in (0, 1):
            before = switch.replay(7, 3, b)
            after = switch.replay(7, 3, b, flip="command")
            self.assertEqual((before.pin, after.pin), (b, b))
            self.assertEqual((after.count, after.marker, after.payload),
                             (14 if b else 1, "F", switch.PAYLOAD))
        changed = switch.replay(7, 3, 0, flip="report")
        self.assertEqual((changed.report, changed.count, changed.payload), (1, 1, switch.PAYLOAD))

    def test_reference_and_common_program(self):
        raw = switch.program(1, True)
        for h in (0, 1):
            self.assertEqual(switch.install(h, 1, True).data[:len(raw)], raw[::-1])
        slow = switch.replay(2, 1, 1, backend="python")
        self.assertEqual(slow.engine, "python")
        self.assertEqual(slow[1:], switch.replay(2, 1, 1)[1:])

    def test_invalid(self):
        for params in ((-1, 1), (1, 2)):
            with self.assertRaises(ValueError):
                switch.program(*params)
        with self.assertRaises(ValueError):
            switch.program(1, 1, "")
        with self.assertRaises(ValueError):
            switch.replay(0, 1, 1, flip="command")
        with self.assertRaises(ValueError):
            switch.replay(1, 1, 1, flip="report")


if __name__ == "__main__":
    unittest.main()
