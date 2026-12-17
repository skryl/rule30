import itertools
import unittest

from research.double_tape_pent.overview.double_tape_pent import DECODE, LABEL
from research.double_tape_pent.watch.double_tape_pent_watch import ID, PERIOD, PIN, TURN, WIDTH, ask, build, command, detector, hits
from research.general.orbits.orbits import sample
from research.two.five_maps.two_five_maps import CODES, MAPS


def action(loop):
    """Decode primitive two-turn packets independently of compile_map."""
    s = LABEL
    for index in range(0, 10, 2):
        key, follower = loop.commands[index:index + 2]
        assert follower == CODES[1]
        m = MAPS[CODES.index(key)]
        s = tuple(m[q] for q in s)
    return tuple(DECODE[q] for q in s)


class PentWatchTest(unittest.TestCase):
    def test_all_maps(self):
        for f in itertools.product(ID, repeat=5):
            for flag in (False, True):
                a, b, c = map(action, command(flag, f))
                self.assertEqual(a, TURN if flag else ID)
                self.assertNotEqual(b[0], 1)
                self.assertNotEqual(c[0], 1)
                self.assertEqual(tuple(c[b[a[q]]] for q in ID), f)

    def test_skipped_and_rearmed(self):
        program = [command(True, ID), command(False, ID), command(True, ID)]
        self.assertEqual(hits(program, 0), [0, 2*PERIOD])
        self.assertEqual(hits(program, 4), [])
        x, t = build(program, 0)
        y, _ = build(program, 4)
        self.assertEqual(t, 2*PERIOD)
        self.assertEqual(x.start, -WIDTH-t)
        self.assertEqual([i+x.start for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b], [-2])
        self.assertEqual(len(detector()), WIDTH)

    def test_constant_and_turn(self):
        program = [command(True, (1,)*5), command(True, (0,)*5), command(True, TURN)]
        self.assertEqual(hits(program, 0), [0, 2*PERIOD])
        self.assertEqual(hits(program, 3), [2*PERIOD])

    def test_pin(self):
        code = [ask(True, 0), ask(True, 1), command(True, ID)]
        x, _ = build(code, 0)
        windows = [(PIN, -249, 1), (PIN+PERIOD, -249, 1)]
        self.assertEqual(list(sample(x, windows)[1]), ["0", "1"])
        self.assertEqual(hits(code, 0), [0])
        self.assertEqual(hits(code, 0, flip=(PIN, -249)), [0, PERIOD, 2*PERIOD])
        self.assertEqual(hits([ask(True, 1)] + code[1:], 0), [0, PERIOD, 2*PERIOD])

    def test_invalid(self):
        for program in ([], [()], [ask(True, 0)[:2]]):
            with self.assertRaises(ValueError):
                build(program, 0)
        for args in [(1, (1, 2)), (2, ID), (0, (5,)*5)]:
            with self.assertRaises(ValueError):
                command(*args)
        with self.assertRaises(ValueError):
            hits([ask(True, 1)], 0, flip=(1, -1))


if __name__ == "__main__":
    unittest.main()
