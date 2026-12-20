from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import borrow_toggle_fork as lib
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Fork(TestCase):
    def test_layout(self):
        for k in (0, 5, 37):
            prefix = lib.layout("00000", "FR", k)
            self.assertEqual(prefix.start, -411-1152*2-4*lib.date(k))
            self.assertEqual(lib.sign_site(k, 8), lib.rim(k))
            self.assertEqual(lib.sign_site(k, lib.date(k)), 7)
            trial = lib.layout("11111", "FR", k)
            diff = {i+trial.start for i, (a, b) in
                    enumerate(zip(prefix.data, trial.data, strict=True)) if a != b}
            self.assertEqual(diff, set(range(lib.rim(k)+2, lib.rim(k)+7)))
        with self.assertRaises(ValueError):
            lib.sign_site(0, 7)

    @skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_gate(self):
        for values in product(range(2), repeat=5):
            b, g, h, d, low = values
            expected = 1-b if g or h else (b if low else (1-d)*(1-b))
            inputs = "".join(map(str, values))
            for k in (0, 7):
                y = lib.replay(inputs, "RFR", k, east="0011110001")
                bit = expected ^ (k % 2)
                self.assertEqual(y.bit, bit)
                self.assertEqual(y.register, "1100" if bit else "0011")
                self.assertEqual(y.reports, (lib.date(k)+193+576*(1-bit),))

    @skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_each_sign_cell(self):
        k = 7
        t = lib.date(k)
        script = lib.write.block(8, 137, 137, subtract=True)+"R"
        hit = t+193+8*288
        for data, bit in (("00000", 0), ("01011", 0), ("10000", 1)):
            live = lib.replay(data, script, k, extra=48)
            self.assertEqual(live.reports, (hit,) if bit else ())
            for r in range(8, t+1):
                edit = (r, lib.sign_site(k, r))
                changed = lib.replay(data, script, k, flip=edit, extra=48)
                self.assertEqual(changed.reports, () if bit else (hit,))
                self.assertEqual(changed.register, str(1-bit)*(len(script)+1))


if __name__ == "__main__":
    main()
