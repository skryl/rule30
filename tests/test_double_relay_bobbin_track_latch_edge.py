import unittest

from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.double_relay_bobbin_track.latch_edge import double_relay_bobbin_track_latch_edge as edge
from research.double_relay_bobbin_track.latch import double_relay_bobbin_track_latch_layout as old
from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import stretch
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import chunks
from research.track.clock_repeat.track_clock_repeat import latch


class EdgeTests(unittest.TestCase):
    def test_bank(self):
        control = (Row("broadcast", True, (0,), (0,)), Row("prefix", True, (1,), (1,)))
        layout = edge.Layout(control)
        prior = old.Layout(control).literal()
        bank = layout.literal()
        b = layout.B
        self.assertEqual(bank, "".join("1" if i % (4*b) == 2*b else bit
                                       for i, bit in enumerate(prior)))
        self.assertEqual((bank[0], bank[-1]), ("1", "0"))
        for lane, (m, off) in layout.lanes.items():
            for s in layout.symbols:
                if layout.ok(lane, s):
                    self.assertEqual(bank[(off-s) % m::m], prior[(off-s) % m::m])
        for m in (2*b, 8*b, 16*b):
            self.assertEqual(bank[m//4::m], ("0" if m == 2*b else "1")*(layout.N//m))
            self.assertEqual(bank[-(m//4)], "0" if m == 2*b else "1")
            for j in range(m//2):
                self.assertEqual(layout.prior_ones(m//2, j), bank[j::m//2].count("1"))
        for i in range(0, len(bank), 173):
            self.assertEqual(layout.bit(i), int(bank[i]))
        literal = latch(bank[:-1])
        for phase, rule in enumerate(literal.rules):
            raw = stretch(rule)
            self.assertEqual(len(raw), layout.lengths[phase])
            for i in set(range(min(len(raw), 48))) | set(range(max(0, len(raw)-48), len(raw))) | set(
                    range(0, len(raw), 991)):
                self.assertEqual(layout.rule_bit(phase, i), int(raw[i]))

    def test_sweep(self):
        for kind in ("broadcast", "localStep", "prefix", "halt"):
            out = () if kind == "halt" else (0,)
            layout = edge.Layout((Row(kind, True, out, out),))
            root = edge.initial(layout, (0, 0) if kind == "prefix" else (0,))
            bank = layout.literal()
            raw = "".join(chunks(root, bank))
            m = 4*(len(raw) & -len(raw))
            self.assertEqual(int(raw[-(m//4)]), edge.marker(layout, root))
            self.assertEqual(edge.marker(layout, root), int(kind != "halt"))
            next_word, sweeps, commands = edge.advance(layout, root)
            self.assertEqual("".join(chunks(next_word, "1")), "0"+raw[m//2::m])
            self.assertEqual(next_word.blocks == 0, kind == "halt")
            cost = sum(44*((len(raw)+(1 << i)-1) >> i) for i in range(sweeps))
            cost += 16*(layout.N-1)*raw[::m//2].count("1")
            self.assertEqual(commands, cost)

    def test_script(self):
        state = deck.State(0, 0, 0)
        layout = edge.Layout(deck.rows())
        self.assertEqual((layout.N, layout.B), (12885098496, 4096))
        self.assertEqual(sum(layout.lengths), 206161576048)
        for table in ((("halt",),), (("incX", 0),)):
            new = list(edge.script(table, state, 12))
            first = next(old.script(table, state, 0))[1]
            self.assertEqual(new[0][1].word.bits, first.word.bits+layout.N)
            markers = [edge.marker(layout, item.word) for _, item in new]
            if table[0][0] == "halt":
                self.assertEqual(markers, [1, 1, 1, 1, 0, 0])
                self.assertEqual(new[-1][1].word.bits, 1)
                self.assertEqual(new[-1][1].commands, 2584388300991362439726104828267434563720)
            else:
                self.assertEqual(markers, [1]*13)


if __name__ == "__main__":
    unittest.main()
