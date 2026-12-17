import unittest
from random import Random

from research.double_tape.alarm.double_tape_alarm import PATTERN, STATION, finish, hits, mount, src, terminal
from research.double_tape.cascade.double_tape_cascade import digits
from research.double_tape.gapped.double_tape_gapped import stock
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row


class StationaryAlarmTests(unittest.TestCase):
    def test_terminal_and_command(self):
        for b in (0, 1, 1024, 2**26+3):
            n = len(digits(b))
            t = finish(n)
            low, high = terminal(b, 0), terminal(b, 1)
            self.assertEqual((low.start, low.left, low.right), (high.start, high.left, high.right))
            diff = [low.start+i for i, (u, v) in enumerate(zip(low.data, high.data)) if u != v]
            self.assertEqual(diff, [200+t])
            self.assertEqual(hits(low, t+2020), [])
            on = hits(high, t+2020)
            self.assertEqual(on[0] if on else None, t-8 if b == 0 else None)
            self.assertEqual(on, hits(low, t+2020, flip=200+t))

    def test_arbitrary_guarded_sources(self):
        rng = Random(30127)
        for n in (0, 1, 8, 19, 40):
            t = finish(n)
            self.assertTrue(112*n+16 <= t <= 112*n+816)
            j = 41-19*n
            for flag in (0, 1):
                width = 16*n+37
                while True:
                    bits = rng.getrandbits(width)
                    if (evolve(bits, 8*n) & 3) == 2+flag:
                        break
                row = Row(f"{bits:0{width}b}"[::-1], start=j, right="11001")
                alarm = mount(row, j, n)
                self.assertEqual(cone(alarm, src(n), src(n)+width+37), cone(row, j, j+width+37))
                cut = 200-t
                self.assertEqual(cone(alarm, cut-10*t-400, cut-10*t-240), stock(cut-10*t-400, 160))
                windows = [(8*n, src(n)+8*n, 2), (t-8, STATION, 17), (t, 40, 162)]
                _, (signal, event, tail) = sample(alarm, windows, "python")
                self.assertEqual(signal, f"{flag}1")
                self.assertEqual(event, PATTERN[:-1]+str(flag))
                self.assertEqual(tail, stock(40, 160)+signal)
                self.assertEqual(hits(alarm, t-8), [t-8] if flag else [])
                if not flag:
                    self.assertEqual(hits(alarm, t+202), [])

    def test_lower_input_does_not_read_past_the_cut(self):
        n, j = 4, -13
        top = ("01101110"*8)
        rows = [mount(Row(top, start=j, right=tail), j, n) for tail in ("0", "1", "11010")]
        for row in rows[1:]:
            first = rows[0]
            self.assertEqual((row.start, row.left), (first.start, first.left))
            self.assertEqual(cone(row, row.start, src(n)), cone(first, first.start, src(n)))

    def test_invalid_time(self):
        with self.assertRaises(ValueError):
            mount(Row("01"), 0, -1)


if __name__ == "__main__":
    unittest.main()
