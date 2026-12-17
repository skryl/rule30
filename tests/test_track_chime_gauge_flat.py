import unittest

from research.track_chime.gauge_flat.track_chime_gauge_flat import Film, Limit, Reading
from research.track_chime.flights.track_chime_flights import pack
from research.track_chime.ribbon.track_chime_ribbon import install


class FlatTests(unittest.TestCase):
    def test_changes(self):
        self.assertEqual(list(Film(install("1"), 340).run(["0"])), [
            Reading(8, 3, "00", "1", 3, 1),
            Reading(80, 7, "1111", "0"),
            Reading(320, 16, "01010101", "E"),
        ])

    def test_threshold(self):
        film = Film(install("10"), 1100)
        for r, d in enumerate((1, 3, 4, 6, 7, 9, 15, 16)):
            if r == 0:
                continue
            for t in range(1024):
                self.assertEqual(film.stable(d, t), t % (1 << r) == 0)

    def test_schedule(self):
        for rules, tape, count in [
            ([""], "", 1), ([""], "100", 4), (["0"], "10", 4),
            (["0", "1", ""], "110", 2), (["10", ""], "1", 3),
        ]:
            film = Film(install(tape), 5000)
            trace = list(film.run(rules, count))
            self.assertEqual(len(trace), count)
            for i, item in enumerate(trace):
                self.assertEqual(item.tick, 8**i*(5+pack(tape)))
                self.assertEqual(item.value, tape[:1] or "E")
                if item.lag is not None:
                    self.assertLess(item.lag, 2*8**(i+len(tape)-1))
                tape = tape[1:]+(rules[i % len(rules)] if tape.startswith("1") else "")

    def test_limit_is_not_empty(self):
        with self.assertRaises(Limit):
            list(Film(install("1"), 25).run(["1"]))


if __name__ == "__main__":
    unittest.main()
