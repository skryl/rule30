"""Physical two-bit gates, common addresses and causal replay."""

from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_west_quad as quad


def reference(program, state, flip=None):
    history = [state]
    for i, key in enumerate(program):
        if i == flip:
            state ^= 2
        state = quad.table(key)[state]
        history.append(state)
    return tuple(history)


class Encoding(TestCase):
    def test_tables(self):
        self.assertEqual(len({quad.table(k) for k in range(64)}), 64)
        for k in range(64):
            chunks = list(quad.parts(k))
            self.assertEqual(len(chunks), 6)
            self.assertEqual(sum(map(len, chunks)), 84)
            self.assertTrue(all(w.startswith("333") for w in chunks))
            self.assertEqual(len(quad.pulses([k])), 66)
        for i in range(4):
            self.assertEqual(quad.table(quad.parse("dec"))[i], (i-1) % 4)
            self.assertEqual(quad.table(quad.parse("inc"))[i], (i+1) % 4)
            self.assertEqual(quad.table(quad.parse("zero"))[i], 2*int(i == 0))
            self.assertEqual(quad.table(quad.parse("drop"))[i], i & 2)

    def test_literal_slots(self):
        code = [1, 20, 44, 61, 38]
        x = quad.finite(code, 0)
        self.assertEqual((x.row.start, len(x.row.data)), (1-132*len(code), 132*len(code)+16))
        self.assertEqual((x.row.left, x.row.right), ("0", "0"))
        for i, expected in enumerate(([], [8, 10], [16], [8, 10, 16])):
            y = quad.finite(code, i)
            self.assertEqual([j for j in range(x.row.start, 17) if x.row[j] != y.row[j]],
                             expected)
        with self.assertRaises(ValueError):
            quad.parse("64")
        with self.assertRaises(ValueError):
            quad.literal(4)


@skipUnless(EXE.is_file(), "build orbit_fast")
class Physical(TestCase):
    def test_all_256(self):
        for key, state in product(range(64), range(4)):
            x = quad.finite([key], state)
            z = quad.observe(x)
            self.assertEqual(z.states, (state, quad.table(key)[state]))
            self.assertEqual(z.copies, tuple(s % 2 for s in z.states))
            self.assertEqual(z.terminal, (84, -40, -32))

    def test_long_run_and_edits(self):
        code = list(map(quad.parse, ("dec", "xor", "inc", "nor", "and", "hold")))*20
        x = quad.finite(code, 1)
        for flip in (None, 0, 71, 76, 104, 119):
            z = quad.observe(x, flip=flip)
            self.assertEqual(z.states, reference(code, 1, flip))
            self.assertEqual(z.copies, tuple(s % 2 for s in z.states))
            self.assertEqual(z.terminal, (10080, -5752, -5744))

    @skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_live_source(self):
        code = list(map(quad.parse, ("dec", "xor", "inc", "nor", "and", "hold")))
        for d in (0, 1):
            x = quad.linked(f"00{d}00", "1", code, 1)
            self.assertEqual((x.time, x.source), (53484, (55, -25374)))
            for flip in (None, "source", 2):
                z = quad.observe(x, flip=flip)
                self.assertEqual(z.mark, d)
                s = 1 + 2*((1-d) ^ int(flip == "source"))
                self.assertEqual(z.states, reference(code, s, flip))
                self.assertEqual(z.terminal, (53988, -53764, -53756))


if __name__ == "__main__":
    main()
