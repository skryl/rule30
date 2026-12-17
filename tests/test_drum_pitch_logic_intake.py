import unittest

from research.drum.pitch_logic.drum_pitch_logic import NAND
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import CHOOSE, GAP, ROUTE, install, replay, write
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card
from research.general.orbits.orbits import EXE, sample

STOP = Card("stop", True, 0)


class IntakePairTests(unittest.TestCase):
    def test_only_two_initial_cells(self):
        self.assertEqual((len(GAP), len(ROUTE)), (36, 162))
        rows = [install((CHOOSE,), u, pair=True) for u in range(4)]
        for row, want in zip(rows, ([], [54], [15], [15, 54])):
            self.assertEqual(row.start, rows[0].start)
            self.assertEqual(row.start+len(row.data), 2533)
            self.assertEqual([i for i in range(row.start, 2533) if row[i] != rows[0][i]], want)

    def test_two_independent_admissions(self):
        # The second input has to survive the first full card. Check
        # its first differing site before starting the quiet transfer.
        wakes = []
        for u in range(4):
            a, c = divmod(u, 2)
            with self.subTest(a=a, c=c):
                _, events, result, wake = replay((CHOOSE,), u, pair=True)
                self.assertEqual([(e.incoming, e.phase) for e in events], [(a, 0), (c, a)])
                self.assertEqual(result, a ^ c)
                self.assertEqual(events[0].sends, "000000100" if a else "000000000")
                second = ("000100000" if a else "000000100") if c else "000000000"
                self.assertEqual(events[1].sends, second)
                wakes.append(wake)
        for a, offset in enumerate((538, 551)):
            x, y = wakes[2*a:2*a+2]
            self.assertEqual(x[:offset], y[:offset])
            self.assertNotEqual(x[offset], y[offset])

    def test_ordinary_stop_and_rearm(self):
        for u in range(4):
            a, c = divmod(u, 2)
            _, events, result, _ = replay((STOP, STOP), u, right="101001", pair=True)
            self.assertEqual(events[1].reports, "100000000" if c and not a else "000000000")
            self.assertEqual((events[2].incoming, events[2].phase), (0, a ^ c))
            self.assertEqual(events[2].reports, "000000000")
            self.assertEqual(result, a ^ c)

    def test_all_tables_in_one_column_and_one_strip(self):
        def tables(words):
            # Bit u of each hexadecimal digit is the value on input u.
            return "".join(f"{int(''.join(bits[::-1]), 2):x}" for bits in zip(*words))

        points = [(3465, -1128, 16)] + [(t, -1194, 1) for t in range(3516, 3532)]
        for card, right in ((CHOOSE, "0"), (STOP, "1011001")):
            with self.subTest(card=card):
                reads = [sample(install((card,), u, right, pair=True), points)[1] for u in range(4)]
                self.assertEqual(tables([v[0] for v in reads]), "1fd62b3784ce59a0")
                self.assertEqual(tables(["".join(v[1:]) for v in reads]), "cb7a219f06d5384e")

    def test_two_bit_writeback(self):
        # The arrivals come in order (a,c). The second door has (c,a).
        # Write their XOR and AND together, then update the new pair.
        add = (0, 2, 2, 1)
        for u in range(4):
            a, c = divmod(u, 2)
            first = 2*(a ^ c) + (a & c)
            expected = [2*c+a, first, NAND[first]]
            self.assertEqual(write(2, (add, NAND), u)[1], expected)
            self.assertEqual(write(3, (add, NAND), u, "python", "11011")[1], expected)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_and_reference(self):
        for u in range(4):
            ordinary = replay((CHOOSE,), u, "scalar", pair=True)
            other = replay((CHOOSE,), u, "python", "1101", pair=True)
            self.assertEqual(ordinary[1:], other[1:])


class RepeatedIntakeTests(unittest.TestCase):
    def test_input_cell_and_arbitrary_tail(self):
        for b in (0, 1):
            row = install((CHOOSE,), b)
            other = install((CHOOSE,), b+2)
            self.assertEqual(row.start+len(row.data), 19)
            self.assertEqual([i for i in range(row.start, 19) if row[i] != other[i]], [15])
            for a in (0, 1):
                _, events, result, _ = replay((CHOOSE,), 2*a+b, right="1011001")
                self.assertEqual((events[0].incoming, events[0].phase, result), (a, b, a ^ b))

    def test_repeated_port_contacts(self):
        program = (CHOOSE, STOP, CHOOSE)
        for u in range(4):
            _, events, result, _ = replay(program, u)
            _, edited, changed, _ = replay(program, u, invert=(2,))
            self.assertEqual(edited[:2], events[:2])
            self.assertEqual(edited[2].phase, events[2].phase)
            self.assertNotEqual(edited[2].incoming, events[2].incoming)
            self.assertNotEqual(changed, result)

    def test_invalid_arguments(self):
        for u in (-1, 4):
            with self.assertRaises(ValueError):
                install((CHOOSE,), u)
        with self.assertRaises(ValueError):
            replay((CHOOSE,), 0, pair=True, invert=(0,))
        with self.assertRaises(ValueError):
            replay((), 0)


if __name__ == "__main__":
    unittest.main()
