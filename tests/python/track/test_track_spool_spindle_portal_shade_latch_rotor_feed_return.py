from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twin_quartet_weight as weight
from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_latch_rotor_control import compile_map
from research.track.spool.spindle_portal_shade_latch_rotor_feed_return import install, replay


class RotorFeedReturnTest(TestCase):
    @skipUnless(EXE.is_file(), "build orbit_fast for full replays")
    def test_pair_projection(self):
        expected = ((3, 2, 4, 1), (0, 7, 5, 6))
        exteriors = set()
        for flag in range(2):
            low = None
            for x, y in product(range(2), repeat=2):
                source = weight.direct(0, f"{x}{y}")
                m = install(source, 2, flag, "", 0x2A)
                _, count, parity, labels, bit, visits = replay(m, 3)
                q = expected[flag][2*x+y]
                self.assertEqual((count, parity, labels), (x+(x ^ y), x ^ y, (q,)))
                self.assertEqual(bit, (0x2A >> q) & 1)
                self.assertEqual(visits, str(bit)*3)
                row = m.drive.row
                exteriors.add((row.start, row.left, row.right))
                if low is None:
                    low = row.data
                diff = {row.start+j for j, (u, v) in enumerate(zip(low, row.data, strict=True))
                        if u != v}
                active = (set(source.pins(0)) if x else set())
                active.update(source.pins(1) if y else set())
                self.assertEqual(diff, active)
                self.assertTrue(all(u <= v for u, v in zip(low, row.data, strict=True)))
        self.assertEqual(len(exteriors), 1)

    @skipUnless(EXE.is_file(), "build orbit_fast for full replays")
    def test_round_trip(self):
        table = "35476102"
        for b in range(2):
            q = weight.connected("110", b, "APAA", 0x10, "01")
            m = install(q, 2, 0, compile_map(table), 1 << int(table[2]))
            _, i, p, states, bit, visits = replay(m, 4)
            self.assertEqual((i, p), (19*b+1, 1-b))
            self.assertEqual(states[0], 4 if b else 2)
            self.assertEqual(states[-1], int(table[states[0]]))
            self.assertEqual(bit, 1-b)
            self.assertEqual(visits, str(1-b)*4)

    def test_invalid(self):
        q = weight.direct(0, "01")
        with self.assertRaises(ValueError):
            install(q, 1, 0, "", 1)
        with self.assertRaises(ValueError):
            install(q, 2, 0, "Z", 1)
