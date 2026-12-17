import unittest

from research.watch_head_canal.twin_nor.watch_head_canal_twin_nor import automaton, board, replay, source


class TwinNorTests(unittest.TestCase):
    def test_panel(self):
        for pair in ("00", "01", "10", "11"):
            r = replay(pair, (), right="11101", n=1)
            self.assertEqual(r.final, pair)
            self.assertEqual(r.alarm, 3440 if pair == "00" else None)

    def test_inputs(self):
        fs = ("0231", "1230")
        a = board("00", fs)
        b = board("11", fs)
        j = source(len(fs), 0)+23+75*len(fs)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.start, b.start)
        self.assertEqual([a.start+i for i, (u, v) in enumerate(zip(a.data, b.data)) if u != v],
                         [j+6, j+10])

    def test_feedback(self):
        fs = ("2130",)*3
        r = replay("00", fs)
        self.assertEqual([s.pair for s in r.stations], ["00", "10", "11", "00"])
        self.assertEqual((r.packet, r.fire, r.alarm), (549, 62985, 62993))
        for i in range(4):
            for pin in ("a", "b"):
                x = replay("00", fs, flips=((i, pin),), right="11000101")
                self.assertEqual((x.packet, x.fire, x.alarm), (None, None, None))

    def test_pair_replacement(self):
        for i in (0, 1, 2):
            r = replay("11", ("0123",)*2, flips=((i, "a"), (i, "b")))
            self.assertEqual((r.final, r.alarm), ("00", 42583))

    def test_automaton(self):
        maps = {"0": "0123", "1": "1230"}
        for letters in ("", "11", "10"):
            fs = automaton(letters, maps, {1, 3})
            self.assertEqual(fs[-1], "2020")
            r = replay("00", fs)
            self.assertEqual(r.alarm is not None, letters == "10")

    def test_scalar(self):
        fs = ("1230",)
        a, b = replay("11", fs), replay("11", fs, backend="python")
        self.assertEqual((a.stations, a.final, a.fire, a.alarm),
                         (b.stations, b.final, b.fire, b.alarm))


if __name__ == "__main__":
    unittest.main()
