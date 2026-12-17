import unittest

from research.compass_growth.counter_race_pair_tag_nand.compass_growth_counter_race_pair_tag_nand import (
    PAIRS, encode, first_suffix, observe, tape,
)
from research.compass_growth.counter_race_pair_tag_nand_veto.compass_growth_counter_race_pair_tag_nand_veto import (
    PINS, pins, replay, station, windows,
)


class TestPairTagNandVeto(unittest.TestCase):
    def test_same_site_logic(self):
        for n in (0, 1, 3):
            for pair in PAIRS:
                x, y = map(int, pair)
                rows = pins(n, pair)
                self.assertEqual("".join(rows[i][2] for i in (1, 2, 3)), f"{1-y}{x}{x*y}")
                self.assertEqual("".join(rows[i][3] for i in (0, 3, 5)), f"{y}{1-x}{1-x*y}")
                self.assertEqual(rows[5][0]+rows[9][0], 2*str(1-x*y))
                if x:
                    self.assertEqual(rows[10][1], str(y))

    def test_substitute_inputs(self):
        for pair in PAIRS:
            base = pins(0, pair)
            for replacement in PAIRS:
                a, b = map(int, replacement)
                actual = pins(0, pair, "python", replace=replacement)
                self.assertEqual(actual[0], base[0])
                self.assertEqual(actual[1], f"0{1-a}{1-b}"+base[1][3])
                self.assertEqual(actual[2][:2], f"{a}{1-a*b}")

    def test_exact_ordinary_and_reverse(self):
        for n in (0, 1, 3):
            t = first_suffix(n)
            for pair, delay in (("00", 2), ("01", 13), ("10", 11), ("11", None)):
                trial = replay(n, pair, laps=50)
                self.assertEqual(trial.edits, ())
                self.assertEqual(trial.trace.first, None if delay is None else t+delay)
            live = replay(n, "11", pin="returnNand")
            self.assertEqual(live.edits, ((t+9, 8),))
            self.assertEqual(live.trace[2:], (t+11, t+24, t+28))
            before = observe(encode(tape(n, "11")), t+30, edits=live.edits)
            self.assertGreater(before.first, t+11)
            words = {r.tick-t: r.decoded for r in live.trace.reads}
            self.assertEqual([words[i] for i in (0, 1, 2, 11)], ["11", "10", "011", ""])

    def test_output_changes_only_younger_symbols(self):
        for n in (0, 2):
            t = first_suffix(n)
            z = encode(tape(n, "10"))
            trial = replay(n, "10", pin="nand")
            a = windows(z, t+2, t+5, -28, 65)
            b = windows(z, t+2, t+5, -28, 65, edits=trial.edits)
            self.assertEqual([i-28 for i, (x, y) in enumerate(zip(a[0], b[0])) if x != y], [9])
            self.assertEqual((a[1][38], b[1][38]), ("0", "1"))
            for site in (8, 11):
                self.assertEqual((a[3][site+28], b[3][site+28]), ("1", "0"))
            old, new = (next(r for r in row.reads if r.tick == t+2)
                        for row in (observe(z, t+3), trial.trace))
            self.assertEqual((old.head, new.head, old.decoded, new.decoded), ("0", "0", "0", "011"))

    def test_equal_future(self):
        for pair in ("10", "11"):
            z = encode(tape(0, pair))
            t = first_suffix(0)
            for i, j in ((2, 9), (9, 8)):
                a = windows(z, t+i+1, t+60, -40, 91, edits=((t+i, j),))
                b = windows(z, t+i+1, t+60, -40, 91, edits=((t+i+1, j+1),))
                self.assertEqual(a, b)

    def test_every_veto_rearms(self):
        for n in (0, 1):
            t = first_suffix(n)
            for pin, (offset, site) in PINS.items():
                trial = replay(n, "10", laps=102, pin=pin)
                self.assertEqual(trial.edits, ((t+offset, site),))
                self.assertEqual(trial.trace[2:], (None, None, None))
                words = {r.tick-t: r.decoded for r in trial.trace.reads}
                for k in range(1, 103):
                    self.assertEqual([words[11*k+i] for i in range(3)], ["11", "10", "011"])
                for drop in (0, 100):
                    u = t+11*(1+drop)
                    run = replay(n, "10", pin=pin, drop=drop)
                    self.assertEqual(run.edits[-1], (u, 8))
                    self.assertEqual(run.trace[2:], (u+13, u+13, u+17))
                    after = {r.tick-u: r.decoded for r in run.trace.reads}
                    self.assertEqual([after[i] for i in (0, 1, 2, 11, 12, 13)],
                                     ["01", "1", "11", "1", "0", ""])

    def test_backends_and_bad_inputs(self):
        z = encode(tape(0, "10"))
        t = first_suffix(0)
        edits = ((t+3, 10), (t+11, 8))
        self.assertEqual(station(z, t+31, "python", edits)[1:],
                         station(z, t+31, "auto", edits)[1:])
        with self.assertRaises(ValueError):
            pins(0, "10", replace="011")
        for pair, opts in (("01", {"pin": "and"}), ("11", {"pin": "nand"}),
                           ("11", {"pin": "returnNand", "drop": 0}), ("10", {"drop": 1}),
                           ("10", {"pin": "other"}), ("11", {"drop": -1}), ("10", {"laps": 0})):
            with self.assertRaises(ValueError):
                replay(0, pair, **opts)


if __name__ == "__main__":
    unittest.main()
