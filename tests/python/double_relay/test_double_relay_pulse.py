import itertools
import unittest

from research.double_relay.frame.double_relay_frame import install, observe as timed
from research.double_relay.guard.double_relay_guard import _bits, _digit, _step
from research.double_relay.pulse.double_relay_pulse import MASK, TAPS, flash, observe, openings
from research.double_relay.wire.double_relay_wire import install as wire
from research.general.orbits.orbits import sample


class PulseTests(unittest.TestCase):
    def test_every_local_cone_and_minimal_projections(self):
        cold, hit = set(), set()
        tags = (60679, 60695, 9937)
        for d, w, q, u in itertools.product(range(4), tags, range(2), range(2)):
            data = _digit(d, _bits(w, 17), "python")+f"{q}1{u}"
            z = int(data[::-1], 2)
            for t in range(14):
                self.assertEqual(flash(z, 30-t), t == 13)
                (hit if t == 13 else cold).add((z >> (13-t)) & 131071)
                z = _step(z)
        self.assertEqual(hit, set(tags))
        self.assertEqual(len(cold), 96)
        # Allow any Boolean predicate of the selected sites.
        for n in range(1, 5):
            solutions = []
            for taps in itertools.combinations(range(17), n):
                mask = sum(1 << i for i in taps)
                if {x & mask for x in hit}.isdisjoint(x & mask for x in cold):
                    solutions.append(mask)
            self.assertEqual(solutions, [MASK] if n == 4 else [])

    def test_every_frame_and_key(self):
        for y in (*range(16), 19, 31):
            g, row = install(y)
            events = tuple(openings(row))
            self.assertEqual(len(events), g.capacity+1)
            self.assertEqual(tuple(observe(row)), tuple(timed(row)))
            self.assertEqual(events[-1], (g.horizon, g.pin, y.bit_count() % 2, True))
            for i, e in enumerate(events):
                self.assertEqual((e.tick, e.site, e.finish),
                                 (13*i, g.site-9*i, i == g.capacity))

    def test_other_tapes_and_live_edit(self):
        for x, y in ((0, 0), (1, 3), (4, 2)):
            g, row = wire(x, y)
            events = tuple(openings(row))
            self.assertEqual((events[-1].tick, events[-1].site), (g.horizon, g.pin))
            for a, b in zip(events, events[1:]):
                requests = [(t, b.site+j, 1) for t in range(a.tick, b.tick+1)
                            for j in TAPS] + [(b.tick, b.site, 1)]
                _, bits = sample(row, requests, flip=(a.tick+11, a.site-7))
                codes = ["".join(bits[i:i+4]) for i in range(0, len(bits)-1, 4)]
                self.assertNotIn("0010", codes[:-1])
                self.assertEqual(codes[-1], "0010")
                self.assertEqual(int(bits[-1]), 1-b.gate)


if __name__ == "__main__":
    unittest.main()
