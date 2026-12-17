from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import LimitError, encode
from research.two_six.rail.two_six_rail import lane
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_scout.two_six_valve_scout import Scout, boot, dispatch, header


class SixValveScoutTest(TestCase):
    def test_discoveries_on_three_seeds(self):
        for seed in (1, (27 << 17)+1, (0x1FFFF << 17)+1):
            reference = Orbit(seed)
            s = Scout(Reply(seed, 72))
            for i in range(12):
                before = s.now
                last = s.sites[-1] if s.sites else 0
                j = s.discover()
                self.assertEqual(j, reference.distance(i))
                self.assertEqual(s.probes, j)
                self.assertEqual(s.now-before, 1+((j-last) << i))
                self.assertEqual(s.row.value, advance(seed, s.now, (1 << 72)-1))
                ref = tuple(reference.digit(s.now-i-1+k, k) for k in range(i+1))
                self.assertEqual(s.phases, ref)

    def test_control(self):
        for op, start, search, t, bit in [
                (("incX", 0), 30089, 7360383, 10856841, 0),
                (("halt",), 15915, 9599359, 10129963, 1)]:
            p, c = (op,), State(0, 0, 0)
            with patch.object(Orbit, "phase", side_effect=AssertionError), \
                    patch.object(Orbit, "distance", side_effect=AssertionError), \
                    patch.object(Orbit, "digit", side_effect=AssertionError):
                s, unit = boot(p, c, 22)
                port, (operands, alarm) = header(s, unit)
            self.assertEqual(unit.port.accepted, start)
            self.assertEqual((s.now, port.accepted, port.now), (search, t, t+19))
            self.assertEqual((operands, alarm), ((1, 0), bit))
            key = encode(p, initial(p, c))
            ref = Orbit(int(lane((0,)*5+key).data, 2))
            self.assertEqual(s.sites, tuple(ref.distance(i) for i in range(22)))
            self.assertEqual(ref.digit(t, 13), bit)
            self.assertEqual(ref.word(t, 10), key[:10])
            with self.assertRaises(LimitError):
                dispatch(s, unit)

    def test_single_marker(self):
        with patch("research.two_six.valve_scout.two_six_valve_scout.lane", side_effect=AssertionError), \
                patch.object(Orbit, "column", side_effect=AssertionError):
            s, u = boot((("incX", 0),), State(0, 0, 0), 22, marker=True)
            port, (values, bit) = header(s, u)
        self.assertEqual((u.port.accepted, s.now, port.accepted), (36233, 10744959, 11596169))
        self.assertEqual((values, bit), ((1, 0), 0))

    def test_explicit_limits(self):
        with self.assertRaises(ValueError):
            boot((("incX", 0),), State(0, 0, 0), cells=16)
        with self.assertRaises(LimitError):
            Scout(Reply(1, 2)).find(2)
