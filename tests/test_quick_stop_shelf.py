import unittest

from research.quick_stop.shelf.quick_stop_shelf import (
    PROGRAM, SITES, START, age, commands, decode, encode, replay, tape,
)


class Shelf(unittest.TestCase):
    def test_raw(self):
        for n in (0, 1, 8, 257):
            data = "01"*n
            for i in range(8):
                w = tape(f"{i:03b}", data)
                x = encode(w)
                self.assertEqual(decode(x), w)
                self.assertEqual((x.start, len(x.left), x.right), (-4, 143, "0"))
                self.assertEqual(len(x.data), 4101+2*len(data))
                self.assertEqual([x[j] for j in SITES], list(map(int, w[:5])))
                self.assertEqual(x.data[START+4:], w[5:]+"1")

    def test_singletons(self):
        w = tape("000", "1101")
        x = encode(w)
        for j, site in zip((0, 2, 4, 5, 7, 9, 11), (87, 84, 81, 4096, 4098, 4100, 4102)):
            y = encode(w[:j]+str(1-int(w[j]))+w[j+1:])
            self.assertEqual([x.start+i for i, z in enumerate(zip(x.data, y.data))
                              if z[0] != z[1]], [site])

    def test_command_boundaries(self):
        for data in ("", "1", "100001", "01"*100):
            for i, limit in enumerate((5, 5, 3, 3, 1, 1, 1, 1)):
                path = commands(tape(f"{i:03b}", data))
                self.assertEqual([p.tick for p in path], [0, 3, 9, 21, 45][:limit])
                self.assertEqual([p.site for p in path], [87, 89, 93, 104, 126][:limit])
                self.assertEqual([p.marked for p in path], [False]*(limit-1)+[bool(i)])

    def test_outcomes(self):
        for data in ("", "001", "10"*20):
            for i, date in enumerate((None, 813, 450, 384, 252, 252, 252, 252)):
                w = tape(f"{i:03b}", data)
                self.assertEqual(replay(w, backend="python").stop, date)
                if i:
                    changed = replay(w, edit=True)
                    self.assertEqual(changed.stop, {5: 813, 6: 450, 7: 384}.get(i))

    def test_unbounded_writes(self):
        for data in ("", "000", "1", "0001", "11001", "10"*50):
            w = tape("000", data)
            history = list(PROGRAM.states(w, 512))
            writes = 0
            for i, ((phase, a), (_, b)) in enumerate(zip(history, history[1:])):
                self.assertLess(age(i, a), age(i+1, b))
                if a.startswith("1"):
                    self.assertEqual((phase, b), (1, a[1:]+"10"))
                    writes += 1
            self.assertEqual(history[-1][1] == "", "1" not in data)
            self.assertEqual(bool(writes), "1" in data)

    def test_bad(self):
        for bad in ("", "0", "000000", "0000011", "01000", "10010", "00002"):
            with self.assertRaises(ValueError):
                encode(bad)
        with self.assertRaises(ValueError):
            replay("00000", edit=True)
        with self.assertRaises(ValueError):
            replay("10001", cycles=60)
