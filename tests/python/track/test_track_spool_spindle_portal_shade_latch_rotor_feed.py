from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay.bobbin_relay_rail_twin_quartet_binary import ACTIONS, SPAN, choose
from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_latch_rotor_control import compile_map
from research.track.spool.spindle_portal_shade_latch_rotor_feed import connect, observe


class FeedTest(TestCase):
    def test_separation(self):
        fields = [connect("110", b, "APAA", 0x10, 0, "010", "10") for b in (0, 1)]
        a, b = fields
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.row.data[:-a.start], b.row.data[:-b.start])
        self.assertEqual(a.row.left, b.row.left)
        self.assertEqual(len(a.row.left), 2*SPAN)
        self.assertEqual(a.port(0), (12351, 17736))
        for k in range(4):
            x, y = [connect("1", 0, "QRT", 0xf, 0, "1"*k+bit+"01") for bit in "01"]
            changed = {x.row.start+i for i, (u, v) in
                       enumerate(zip(x.row.data, y.row.data, strict=True)) if u != v}
            self.assertEqual(changed, set(x.pins(k)))
            self.assertTrue(all(u <= v for u, v in zip(x.row.data, y.row.data, strict=True)))

    @skipUnless(EXE.is_file(), "build orbit_fast for full replays")
    def test_live_count(self):
        for b, c in product(range(2), repeat=2):
            f = connect("110", b, "APAA", 0x10, c, "010", "10")
            _, rotor, answer, labels = observe(f, 9)
            self.assertEqual(answer, int(rotor[-1] == 4))
            self.assertEqual(answer, b)
            self.assertEqual(f.blocks, 19)
            state = "ABCD"[2*b+c]
            expected = [(19*b, state)]
            for bit in "010"+"10"*3:
                state = ACTIONS[int(bit)]["ABCD".index(state)]
                expected.append((19*b, state))
            self.assertEqual(labels, expected)

    @skipUnless(EXE.is_file(), "build orbit_fast for full replays")
    def test_table_to_conditional(self):
        table = "35476102"
        images = ("CDBA", "DBAC")
        for b in range(2):
            word = choose(*images, b)
            f = connect("110", 1, compile_map(table), 1 << 2, 1, word)
            _, rotor, answer, samples = observe(f, len(word))
            self.assertEqual(rotor[-1], int(table[rotor[0]]))
            self.assertEqual(answer, 1)
            self.assertEqual(samples[0], (f.blocks, "D"))
            self.assertEqual(samples[-1], (f.blocks, images[b][3]))

    def test_invalid(self):
        f = connect("", 0, "", 0, 0, "")
        with self.assertRaises(ValueError):
            observe(f, -1)
        with self.assertRaises(ValueError):
            f.port(-1)
