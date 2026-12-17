import unittest

from research.compass_queue.flare_runway import compass_queue_flare_runway as rw
from research.general.orbits.orbits import sample


class Runway(unittest.TestCase):
    def test_layout(self):
        self.assertEqual(len({rw.bits(w) for w in rw.DATES}), 7)
        self.assertEqual(rw.bits(""), 0x1E5F68EA78)
        for w in rw.DATES:
            x = rw.encode(w)
            self.assertEqual((x.start, len(x.data), len(x.left), x.right), (0, 79, 137, "0"))
            self.assertEqual(x[78], 1)
            if w:
                self.assertEqual(x[74], int(w[0]))
            if len(w) == 2:
                self.assertEqual(x[66 if x[74] else 63], int(w[1]))

    def test_single_site(self):
        for w, v, i in (("", "0", 52), ("0", "1", 74), ("0", "01", 51),
                        ("1", "11", 51), ("01", "11", 74),
                        ("00", "01", 63), ("10", "11", 66)):
            x, y = rw.encode(w), rw.encode(v)
            self.assertEqual([j for j in range(79) if x[j] != y[j]], [i])

    def test_route(self):
        self.assertEqual([(v.tick, v.site, v.tape) for v in rw.commands("10")],
                         [(0, 74, "10"), (770, 836, "01"), (818, 878, "1"), (7090, 7140, "1")])
        cells = [(t, i, 1) for t, i in rw.EDITS["10"].values()]
        self.assertEqual(sample(rw.encode("10"), cells, "python")[1], list("11100"))

    def test_alarms(self):
        for w, hit in rw.DATES.items():
            r = rw.replay(w)
            self.assertEqual(r.hits, () if hit is None else (hit,))
            self.assertEqual(r.launch, {"1": 98, "01": 6, "10": 7090, "11": 770}.get(w))

    def test_vetoes(self):
        self.assertEqual(sum(map(len, rw.EDITS.values())), 9)
        for w, cells in rw.EDITS.items():
            for label, flip in cells.items():
                r = rw.replay(w, edit=label)
                self.assertEqual(r.flip, flip)
                self.assertFalse(r.hits)
                if w == "10":
                    self.assertEqual(r.head, int(label != "miss"))

    def test_unedited_child_bit(self):
        x = rw.encode("10")
        for flip in (None, (770, 836)):
            _, bits = sample(x, [(7090, 7140, 1)], "python", flip=flip)
            self.assertEqual(bits, ["0"])

    def test_invalid(self):
        for word in ("101", "x", "2"):
            with self.assertRaises(ValueError):
                rw.encode(word)
        with self.assertRaises(ValueError):
            rw.replay("01", edit="writer")
