from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import LimitError, encode
from research.two_six.valve_loader.two_six_valve_loader import boot, compile_row, pack, patch as source, receive
from research.two_six.valve_scout.two_six_valve_scout import header


class SixValveLoaderTest(TestCase):
    def test_all_short_columns(self):
        for n in range(9):
            words = set()
            for key in product((0, 1), repeat=n):
                row = source(key, n+17)
                words.add(row.value)
                self.assertEqual(row.value & ((1 << 17)-1), 1)
                observed = []
                state = row.value
                for t in range(n):
                    observed.append((state >> (17+t)) & 1)
                    state = advance(state, 1, (1 << row.length)-1)
                self.assertEqual(tuple(observed), key)
            self.assertEqual(len(words), 1 << n)

    def test_program_lengths(self):
        programs = ((('incX', 0),), (('decY', 0, 1), ('halt',)),
                    (('decX', 1, 2), ('incY', 0), ('halt',)))
        for p in programs:
            for pc in range(len(p)):
                for x, y in product(range(3), repeat=2):
                    c = State(pc, x, y)
                    key = encode(p, initial(p, c))
                    row = compile_row(p, c, len(key)+17)
                    self.assertEqual(receive(row), (key, p, pc, x+y+1))

    def test_startup_has_no_program_or_tap_argument(self):
        for op, t, bit in [(('incX', 0), 22665, 0), (('halt',), 32043, 1)]:
            row = compile_row((op,), State(0, 0, 0))
            with patch.object(Orbit, 'column', side_effect=AssertionError), \
                    patch('research.two_six.valve_loader.two_six_valve_loader.initial', side_effect=AssertionError), \
                    patch('research.two_six.valve_loader.two_six_valve_loader.compile_row', side_effect=AssertionError):
                track, u = boot(row, 22)
                port, (values, alarm) = header(track, u)
            self.assertEqual((u.port.accepted, u.pc, u.digits), (t, 0, 1))
            self.assertEqual((values, alarm), ((1, 0), bit))
            self.assertEqual(port.width, 19)
            self.assertGreaterEqual(port.accepted, track.now)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            pack((2,))
        with self.assertRaises(LimitError):
            source((1, 0, 1), 19)
        with self.assertRaises(ValueError):
            receive(source((1, 0, 0, 1, 1, 1, 1)))
