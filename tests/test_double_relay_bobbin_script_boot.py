import unittest

from research.double_relay.bobbin_script_boot import double_relay_bobbin_script_boot as boot
from research.double_relay.bobbin_script_deck.double_relay_bobbin_script_deck import read
from research.two_ray.overview.two_ray import EXAMPLE, State


class BootTests(unittest.TestCase):
    def test_msb_fields_and_size(self):
        self.assertEqual(boot.field(0), (0,))
        self.assertEqual(boot.field(5), (1, 1, 1, 0, 1, 1, 0))
        for n in (0, 1, 2, 3, 4, 9, 100, 1 << 300):
            start = State(2, n, 2*n+1)
            self.assertEqual(boot.cells(EXAMPLE, start),
                             13+4*(n.bit_length()+(2*n+1).bit_length())+
                             start.pc*2+2*len(boot.tape(EXAMPLE)))
            self.assertLessEqual(boot.cells(EXAMPLE, start)+1,
                                 boot.ceiling(len(EXAMPLE), start.x, start.y))
        with self.assertRaises(ValueError):
            boot.field(-2)

    def test_fixed_table_and_wide_input(self):
        layout = boot.Layout(boot.rows(boot.PROGRAM))
        self.assertEqual(len(layout.table), 1053)
        self.assertEqual((layout.B, layout.N), (8192, 51540000768))
        self.assertEqual(layout.lengths, (12, 12, 8, 8, 12, 412320006148, 0, 0))
        s = State(3, 2**100+17, 2**80+23)
        bits = boot.script(EXAMPLE, s)
        word = boot.initial(layout, 18, (0, 0, 0), bits)
        self.assertLessEqual(8*word.bits,
                             515400531968*boot.ceiling(len(EXAMPLE), s.x, s.y))
        snapshot = read(layout, word)
        self.assertEqual(snapshot.state(), State(0, 0, 0))
        self.assertEqual(snapshot.script(), bits)

    def test_register_loading(self):
        start = State(0, 2, 1)
        self.assertEqual([(i, r.sweeps, s) for i, r, s in
                          boot.instructions((("halt",),), start, 54)],
                         [(48, 780, start), (53, 1892, None)])

    def test_rewind_skips_both_fields(self):
        p = (("incY", 1), ("halt",))
        start = State(0, 1, 0)
        self.assertEqual([(i, r.sweeps, s) for i, r, s in boot.instructions(p, start, 64)],
                         [(18, 293, start), (43, 699, start.step(p)), (62, 2212, None)])

    def test_nonzero_label(self):
        p = (("incX", 0), ("halt",))
        start = State(1, 0, 1)
        self.assertEqual([s for _, _, s in boot.instructions(p, start, 54)], [start, None])


if __name__ == "__main__":
    unittest.main()
