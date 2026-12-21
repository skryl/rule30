from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_pilot as pilot


class PilotTest(TestCase):
    def test_period(self):
        width = len(pilot.SEED)
        first = pilot.pivot(pilot.WORD)[width:]
        self.assertEqual(len(first), 206)
        self.assertEqual(pilot.pivot(pilot.WORD*2)[width:], first*2)
        _, rays, prelude = pilot.field()
        self.assertEqual((rays, len(prelude)), (1934, 1446))

    def test_late_pump(self):
        q = pilot.prime.Q
        rotation = q[8:]+q[:8]
        first = pilot.pivot(pilot.WORD)[len(pilot.SEED):]
        _, rays = pilot.prime._feed(206, int(first[::-1], 2), tuple(map(int, rotation[:4])))
        passive = ""
        for c in "0022033":
            size, raw = pilot.prime.FIELDS[int(c)]
            passive += f"{raw:0{size}b}"[::-1]
        self.assertEqual(rays, int(passive[::-1], 2))
        seed = int(pilot.SEED[::-1], 2)
        half = pilot.prime._piece(14, seed % (1 << 14), tuple(map(int, rotation)))
        signal = "".join(map(str, pilot.prime._piece(14, seed >> 14, half)))
        self.assertTrue(signal.startswith(rotation[:4]+2*q+"1222"))
        marker = "2001220122012220212"
        for entry, copies, cost in [("1222", 3, 38), (marker, 1, 13)]:
            count, result = pilot.trigger._pass("0022033"*copies, entry)
            self.assertEqual(count, cost)
            self.assertTrue(result.startswith(marker))

    def test_open_edge(self):
        pilot.local()

    def test_layout(self):
        builder = pilot._Compiler()
        pilot.append_trigger(builder)
        self.assertEqual((builder.width, builder.depth), (pilot.TRIGGER_WIDTH, pilot.TRIGGER_TICKS))
        self.assertEqual(len(pilot.POSITIONS), 2*16-1)
        self.assertLessEqual(pilot.FIRST, pilot.SHIFT)

    def test_replay(self):
        suffix = "01100100011"
        for i in range(len(pilot.POSITIONS)):
            with self.subTest(slot=i):
                _, count, bit, payload = pilot.replay(i, suffix)
                self.assertEqual((count, bit), pilot.response(i))
                self.assertEqual(payload, suffix)
