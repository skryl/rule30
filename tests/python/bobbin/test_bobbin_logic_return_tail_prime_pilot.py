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
