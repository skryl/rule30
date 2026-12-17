from itertools import product
from unittest import TestCase

from research.double.live.double_live import detector
from research.double.live_transfer.double_live_transfer import State, control, cue, decode, homeward, install, replay, snapshots
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.two.compare.two_compare import evolve


class TransferTest(TestCase):
    def test_lean_inputs(self):
        # Length and left-to-right binary residue of Two.Transfer.encoder.data.
        for x, y, size, residue in (
            (0, 0, 1027, 3183430192013153081),
            (1, 2, 3139, 2743010429970658308),
            (4, 1, 4995, 3867079678014342494),
        ):
            row = install(x, y)
            self.assertEqual((row.left, row.right), ("10", "0"))
            self.assertEqual(len(row.data), size)
            self.assertEqual(int(row.data, 2) % 18446744073709551557, residue)
            self.assertEqual(row.start+size-1, 1+64*(x+2*y))

    def check_machine(self, row, initial, ticks):
        visits = replay(row, ticks, "python")
        states = snapshots(row, visits, "python")
        expected = initial
        for v, s in zip(visits, states, strict=True):
            self.assertEqual(s, expected)
            self.assertEqual(v.pc, expected.pc)
            if s.pc == "drain":
                self.assertEqual(v.sensor, s.x == 0)
            if s.pc.startswith("back"):
                self.assertEqual(v.sensor, (s.y > 0) != (s.pc == "back1"))
            expected = expected.step()
            self.assertEqual(expected.pc, v.successor)
        self.assertTrue(states)
        self.assertTrue(visits[-1].pc == "stop" or visits[-1].tick+visits[-1].delay > ticks)
        return visits

    def test_ordinary_program_and_growth(self):
        for x, y in product(range(4), repeat=2):
            final = 64*(2*x+y+2)+59
            visits = self.check_machine(install(x, y), State("drain", x, y), final+384)
            self.assertEqual([v.tick for v in visits if v.pc == "stop"],
                             [] if (x+y)%2 else [final])
            self.assertEqual([v.tick for v in visits if v.pc == "grow"],
                             [final, final+192, final+384] if (x+y)%2 else [])

    def test_arbitrary_interiors_and_independent_return_entry(self):
        for x, y in ((0, 0), (0, 4), (2, 0), (1, 2), (2, 1)):
            units = x+2*y
            row = install(x, y, (1 << (64*units))-1)
            end = 64*(2*x+y+2)+59
            self.assertEqual(replay(row, end+192), replay(install(x, y), end+192))
            self.check_machine(row, State("drain", x, y), end+192)
            payload = (1 << (64*(2+3*x+2*y)))-1
            ret = evolve(homeward(x, y, payload), 2, "python")
            self.check_machine(ret, State("back"+str(x%2), x, y), 64*y+57+192)

    def test_complete_transfer_layouts(self):
        x, y = 3, 2
        row = install(x, y, 0xaccb)
        legs = [(64*k, install(x-k, y+k)) for k in range(x+1)]
        legs += [(64*(x+2+k), homeward(k, x+y-k)) for k in range(x+y+1)]
        for tick, target in legs:
            lo = min(row.start-tick, target.start)-2
            edge = target.start+target.data.rindex("1")
            _, (west, east) = sample(row, [(tick, lo, 1-lo), (tick, edge, 8)], "python")
            self.assertEqual(west, cone(target, lo, 1))
            self.assertEqual(east, "10000000")

    def test_five_taps(self):
        positions = {0, -66, -67, -95, -121}
        for values in product((0, 1), repeat=5):
            fixed = dict(zip(sorted(positions), values))
            rows = [Row("".join(str(fixed.get(k, bit)) for k in range(-121, 1)), -121)
                    for bit in (0, 1)]
            self.assertEqual(control(rows[0]), control(rows[1]))
            self.assertEqual(cue(rows[0]), cue(rows[1]))

    def test_sensor_interventions(self):
        def change(row, dt, t):
            windows = [(dt+t, -121, 124)]
            return [Row(sample(row, windows, "python", flip=flip)[1][0], -121)
                    for flip in (None, (dt, -121))]

        for i, j in product(range(4), repeat=2):
            x = install(i, j, (1 << (64*(i+2*j)))-1)
            before, after = change(x, 0, 64 if i else 130)
            self.assertNotEqual(before[-121], after[-121])
            if i:
                self.assertNotEqual(control(before), control(after))
            y = homeward(i, j, 0x7fff)
            before, after = change(y, 2, 64 if j else 57)
            self.assertNotEqual(control(before), control(after))
            if not i%2:
                for flip in (None, (2, -121)):
                    windows = [(t, -64, 67) for t in range(2, 60)]
                    _, trace = sample(y, windows, "python", flip=flip)
                    self.assertEqual([(t, b) for t, word in enumerate(trace)
                                      for b in (False, True) if word == detector(b)],
                                     [(57, (j > 0) != bool(flip))])

    def test_invalid_inputs(self):
        for x, y, payload in ((-1, 0, 0), (0, 1, -1), (0, 0, 1), (1, 0, 2**64)):
            with self.assertRaises(ValueError):
                install(x, y, payload)
        with self.assertRaises(ValueError):
            homeward(0, -1)
        with self.assertRaises(ValueError):
            replay(install(0, 0), -1)
        with self.assertRaises(ValueError):
            decode(Row("", right="1"))
