import unittest

from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Row
from research.double_relay_bobbin_track.latch import double_relay_bobbin_track_latch_layout as ll
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import Word, chunks
from research.track.clock.track_clock import accepted, detect


class LatchLayoutTests(unittest.TestCase):
    def test_direct_projection(self):
        for kind, flag in (("broadcast", True), ("prefix", True),
                           ("localStep", False), ("halt", False)):
            out = () if kind == "halt" else (0,)
            layout = ll.Layout((Row(kind, flag, out, out),))
            bank = layout.literal()
            self.assertEqual(bank[-1], "0")
            program = latch(bank[:-1]).program
            self.assertEqual(tuple(map(len, program.rules)), layout.lengths)
            for phase, rule in enumerate(program.rules):
                for i in set(range(min(48, len(rule)))) | set(range(max(0, len(rule)-48), len(rule))):
                    self.assertEqual(int(rule[i]), layout.rule_bit(phase, i))
            for lane, (m, offset) in layout.lanes.items():
                for s in layout.symbols:
                    if layout.ok(lane, s):
                        expected = "".join(("1" if r > 0 else "0")*abs(r)
                                           for r in layout.payload(lane, s))
                        self.assertEqual(bank[(offset-s) % m::m], expected)
            initial = ll.initial(layout, (0, 0) if kind == "prefix" else (0,))
            tape = "".join(chunks(initial, bank))
            word, sweeps, commands = ll.advance(layout, initial)
            m = 4*(len(tape) & -len(tape))
            # Each selected high becomes a bank. Compare the literal selectors
            # before expanding these copies, which can exceed a gigabyte.
            self.assertEqual("".join(chunks(word, "1")), "0"+tape[m//2::m])
            self.assertEqual(sweeps, m.bit_length()-1)
            charge = sum(20*((len(tape)+(1 << i)-1) >> i) for i in range(sweeps))
            self.assertEqual(commands, charge+8*(layout.N-1)*tape[::m//2].count("1"))
            self.assertEqual(not word.blocks, kind == "halt")

    def test_emptying_is_replaced_by_a_cycle(self):
        m = latch("010")
        for n in range(1, 17):
            current = 0, "0"*n
            expected = 0
            word, sweeps, commands = ll.settle(Word(n))
            for _ in range(sweeps):
                self.assertNotEqual(current, (0, "0"))
                expected += 20*len(current[1])
                current = m.replay(*current)
            self.assertEqual(current, (0, "0"))
            self.assertEqual((word.bits, word.blocks, commands), (1, 0, expected))
            self.assertEqual(m.replay(*m.replay(*current)), current)

    def test_script(self):
        layout = ll.Layout(deck.rows())
        self.assertEqual((len(layout.table), layout.B, layout.N), (486, 4096, 12885098496))
        self.assertEqual(sum(layout.lengths), 103080788024)
        state = deck.State(0, 0, 0)
        terminal = list(ll.script((("halt",),), state, 20))
        self.assertEqual(terminal[-1][0], 5)
        _, (word, sweeps, commands) = terminal[-1]
        self.assertEqual((word.bits, word.blocks, sweeps), (1, 0, 173))
        self.assertEqual(commands, 807629782263742197216363134454351425560)
        live = list(ll.script((("incX", 0),), state, 12))
        self.assertEqual(live[-1][0], 12)
        self.assertTrue(all(result.word.blocks for _, result in live))

    def test_clock_restart(self):
        for name in ("read", "launch"):
            dates = tuple(getattr(p, name) for p in ll.clock("010", "0", 160))
            self.assertEqual([i for i in range(40) if accepted(dates[i+1]-dates[i])],
                             [0, 10, 20, 34])
            for r in range(40):
                for scale in (1, 2, 1 << 127):
                    restart = (37+scale*(d-dates[r]) for d in dates[r:])
                    self.assertEqual(list(detect(restart)), list(range(20+(-r)%40, 160-r, 40)))
            self.assertFalse(list(detect(dates[1:61])))
            self.assertEqual(list(detect(dates[1:62])), [59])
            for word, hits in (("00100", []), ("00000", [210, 220, 260, 300, 340, 380])):
                self.assertEqual(list(detect(getattr(p, name) for p in ll.clock("010", word, 400))),
                                 hits)


if __name__ == "__main__":
    unittest.main()
