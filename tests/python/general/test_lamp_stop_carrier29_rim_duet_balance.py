"""Raw Rule 30 replays of depletion-triggered paired and quartet gates."""
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rim_duet_balance as b
from research.general.lamp_stop import carrier29_rim_duet_feedback as f
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import EXE, first


def undo(payload, phase, ticks):
    return f.bridge._undo(payload, phase, ticks, False)


def block(payload, p, q):
    s = undo(payload, 1, 144)+pair.field(pair.RELEASE, 0)
    s = undo(s, 4, 344)+pair.field(pair.USE, 0)
    for c in (1, 1, q, 1, p, 1):
        s = undo(s, 7, 573)+pair.field(route.GATE[c], 0)
    s = undo(s, 5, 488)+pair.field(route.fan.FAN[1], 0)
    return undo(s, 10, 976)+pair.counter.slot(0, 5)+pair.counter.slot(0, 0)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Balance(TestCase):
    def test_raw_stock(self):
        for p in (0, 1):
            for q in (0, 1):
                s = undo(block(block("", 1-p, q), p, q), 23, 6)
                self.assertEqual(s, pair.field(b.code(p, q)+b.code(1-p, q), 23))

    def test_selected(self):
        for bits, tick in (("", 1025), ("0", 382341), ("1", 397007)):
            self.assertEqual(b.replay(bits, ("0", "1"))[1], tick)

    def test_quartet(self):
        for pair_bits in ("00", "01", "10", "11"):
            self.assertEqual(b.replay("", (pair_bits,))[1], 1025)
        self.assertEqual(b.replay("1", ("11", "00"))[1], 792989)

    def test_causal_diagnostics(self):
        for program in (("1",), ("00",)):
            self.assertEqual(b.replay("", program, diagnostic=True)[1], 1025)

    def test_fresh_receivers(self):
        program = ("00", "11", "10", "01")
        x = b.board("", program)
        for j in range(8):
            count = program[j % 4].count("1")
            tick = 1025+21618*j+10780
            site = -4366-7714*j
            probes = [(tick+29*r, site+11+29*r, 1) for r in range(count+1)]
            self.assertEqual(b.sample(x, probes)[1], ["0"]*count+["1"])
            result = first(x, b.ALARM, tick+29*count, site=site+29*count)
            self.assertEqual(result[1], tick+29*count)

    def test_delayed_charge(self):
        x = b.board("", ("01",))
        tick, site = 1025+10780+29, -4355+29
        for edit in (False, True):
            charged = int(not edit)
            visits = [(tick, site-11, 12), (tick+3310, site-1087, 1)]
            for j in range(4):
                visits.append((tick+5390+29*charged+21618*j, site-1943+29*charged-7714*j-11, 12))
            flip = (tick, site) if edit else None
            raw = b.sample(x, visits, flip=flip)[1]
            self.assertEqual(raw, [b.ALARM, str(charged)]+[b.ALARM]*4)

    def test_control(self):
        x = b.board("", ("00",), fire=False)
        self.assertIsNone(first(x, b.ALARM, 100000, site=-480)[1])


if __name__ == "__main__":
    main()
