import unittest
from itertools import product

from research.compass_growth.counter_race_pair_tag_shift_echo_carry.compass_growth_counter_race_pair_tag_shift_echo_carry import (
    ALARM, PROGRAM, Layout, encode, first_high_alarm, interrupts, plain,
    replay, template, word,
)
from research.general.orbits.orbits import first, sample


class TestShiftEchoCarry(unittest.TestCase):
    def test_all_choices(self):
        for n in (0, 1, 3):
            for y, x in product((0, 1), repeat=2):
                tape = word(n, y, x)
                g = Layout(len(tape))
                trial = replay(n, y, x, laps=25)
                self.assertEqual(trial.halted, x != y)
                self.assertEqual(trial.first, g.date if x != y else None)
                self.assertEqual(trial.transformed, str(x ^ y))
                self.assertEqual(trial.reading.detector[g.date], ALARM if x != y else "10001")
                for t, (phase, queue) in enumerate(PROGRAM.states(tape, len(trial.items))):
                    self.assertEqual(phase, t % 18)
                    if t < len(trial.items):
                        self.assertEqual(trial.items[t][0], queue[0])
                    else:
                        self.assertEqual(not queue, trial.halted)
                self.assertEqual(t, len(trial.items))
                if x != y:
                    self.assertEqual(t, len(tape)+12+2*y)
                else:
                    self.assertEqual(trial.loop, ("10"*13)[:25] if y else "0"*25)

    def test_single_site_control(self):
        for n in (0, 2):
            g = Layout(144*(n+1))
            rows = {(y, x): encode(word(n, y, x)) for y, x in product((0, 1), repeat=2)}
            for x in (0, 1):
                a, b = rows[0, x], rows[1, x]
                self.assertEqual(a.start, g.low)
                self.assertEqual(a.start+len(a.data), g.edge+1)
                self.assertEqual(a.data[:-2], b.data[:-2])
                self.assertEqual(a.data[-2:], "11")
                self.assertEqual(b.data[-2:], "01")
                self.assertEqual(a.left, b.left)
                self.assertEqual(a.left, rows[0, 1-x].left)
                self.assertEqual((len(a.left), a.right), (143, "0"))
                self.assertEqual(a[g.edge-3], 1-x)
                for y in (0, 1):
                    _, alarm = first(rows[y, x], ALARM, g.date+500, "python",
                                     site=5, flip=(0, g.edge-1))
                    self.assertEqual(alarm, g.date if x == y else None)

    def test_protected_wall(self):
        for x in (0, 1):
            tape = word(0, x, x)
            g = Layout(len(tape))
            z = encode(tape)
            _, (received,) = sample(z, [(g.date, -230, 270)], "python")
            expected = "".join(str(template(x, i)) for i in range(-230, 40))
            self.assertEqual(received, expected)
            self.assertIsNone(first(z, ALARM, 8000, site=5)[1])

    def test_four_cell_alarm(self):
        for n, y, x in product((0, 1), (0, 1), (0, 1)):
            length = 36*(n+1)
            z = plain(length, y, x)
            self.assertEqual(z.data, f"{1-x}0{1-y}1")
            _, b = sample(z, [(t, 0, 1) for t in range(length+300)], "python")
            self.assertEqual("".join(b[length+6:length+10]), f"1{y}0{x ^ y}")
            self.assertEqual(first_high_alarm(b), length+9 if x != y else None)

    def test_runtime_interventions(self):
        for n, y, x in product((0, 1), (0, 1), (0, 1)):
            q = interrupts(n, y, x, laps=8)
            self.assertEqual(q, interrupts(n, y, x, laps=8, backend="python"))
            clean, control, generated = q
            length = 144*(n+1)
            self.assertEqual(control.event, (length, -7))
            self.assertEqual(generated.event, (length+9, 0))
            self.assertEqual(control.detector, generated.detector)
            self.assertNotEqual(clean.detector, generated.detector)
            self.assertEqual(clean.test, str(x ^ y))
            for a, b in zip(clean.loop, generated.loop, strict=True):
                self.assertNotEqual(a, b)

    def test_reject_malformed(self):
        for w in ("", "01", "0"*144, "1001"+"0"*139+"1", "0001"+"0"*140):
            with self.assertRaises(ValueError):
                encode(w)
        for params in ((-1, 0, 1), (0, 2, 1), (0, 1, -1)):
            with self.assertRaises(ValueError):
                word(*params)


if __name__ == "__main__":
    unittest.main()
