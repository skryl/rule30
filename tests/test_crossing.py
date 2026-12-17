import unittest

from research.general.crossing.crossing import Layout, replay, verify, verify_all


def scalar(layout, flip=None):
    """Independent physical Rule 30 rows with coordinates fixed in space."""
    row = {i: int(i % 4 != 3) for i in range(layout.left, 5)}
    for lane, word in enumerate(layout.words):
        row.update(dict(zip(layout.inputs(lane), map(int, word))))
    for t in range(layout.arrival + 5):
        if flip and t == 16*flip[1]+4:
            row[layout.origin(flip[0]) + t] ^= 1
        yield row
        row = {
            i: row.get(i-1, 0) ^ (row.get(i, 0) | row.get(i+1, 0))
            for i in range(min(row)-1, max(row)+2)
        }


class CrossingTest(unittest.TestCase):
    def test_every_input_and_write(self):
        for delay in (0, 1, 4, 11):
            verify_all(delay)

    def test_independent_cells(self):
        for delay in (0, 3):
            before = Layout(("0000", "0000"), delay)
            for i in range(2):
                for k in range(4):
                    edited = list(before.words)
                    edited[i] = "0"*k + "1" + "0"*(3-k)
                    after = Layout(tuple(edited), delay)
                    diff = before.seed() ^ after.seed()
                    self.assertEqual(diff, 1 << (before.inputs(i)[k] - before.left))

    def test_scalar_multi_lane(self):
        layout = Layout(("1001", "0010", "1101"), 2)
        for edit in [None, (0, 1), (1, 3), (2, 4)]:
            verify(layout, edit)
            rows = list(scalar(layout, edit))
            for event in replay(layout, edit):
                raw = "".join(str(rows[event.tick][event.site + k]) for k in range(len(event.raw)))
                self.assertEqual(event.raw, raw)

    def test_specific_crossing(self):
        layout = Layout(("1001",), 1)
        events = [e for e in replay(layout) if e.kind != "walk"]
        self.assertEqual([e.tick for e in events], [0, 4, 16, 20, 32, 36, 48, 52])
        self.assertEqual([e.site for e in events], [-78, -74, -62, -58, -46, -42, -30, -26])
        self.assertEqual([e.raw[0] for e in events], list("10011000"))
        after = [e for e in replay(layout, flip=(0, 1)) if e.kind != "walk"]
        self.assertEqual([e.raw[0] for e in after], list("10000111"))

    def test_autonomous_return(self):
        layout = Layout(("1001",))
        self.assertEqual(layout.return_time(), 131072)
        first = list(replay(layout))
        repeated = list(replay(layout, cycles=2))
        self.assertEqual(repeated[:len(first)], first)
        for a, b in zip(first, repeated[len(first):]):
            self.assertEqual(a.raw, b.raw)
            self.assertEqual(a.tick + 131072, b.tick)
            self.assertEqual(a.site + 131072, b.site)

    def test_invalid_requests(self):
        for args in [(("0",), 0), (("0000",), -1), (("000x",), 0)]:
            with self.assertRaises(ValueError):
                Layout(*args)
        with self.assertRaises(ValueError):
            list(replay(Layout(("0000",)), flip=(0, 1)))


if __name__ == "__main__":
    unittest.main()
