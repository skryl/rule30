import unittest

from research.cyclic.scan.cyclic_scan import PIN, labels
from research.cyclic.scan_canal.cyclic_scan_canal import LEFT, PACKETS, PANEL, layout, replay, seed
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class CanalScanTest(unittest.TestCase):
    def test_length_only_geometry(self):
        self.assertEqual((len(LEFT), len(PANEL), PANEL[-1]), (533, 30, "0"))
        for m in range(12):
            b = layout(m)
            self.assertEqual((b.links-b.stage-8) % 26, 0)
            self.assertEqual(b.release % 26, 0)
            self.assertEqual(layout(m, 1).laps, b.laps+129)
            self.assertEqual(b.cut+157+16560*m, b.shift+90+2263*m)
            self.assertEqual(b.stage % 17, 9)
            for j in range(17):
                k = b.stage-j
                self.assertLess(k % 17+4*(k//17), b.links)

    def test_empty_unpacked_and_interventions(self):
        z = replay("", backend="python")
        self.assertEqual(z.pending, "")
        self.assertEqual((z.first_low_pair, z.board.laps), (8731, 333))
        self.assertEqual([w for _, w, _ in z.commands], ["1", "10", "0", ""])
        for mode in ("contact", "operand"):
            a = replay("", edit=mode, backend="python")
            self.assertEqual([w for _, w, _ in a.commands], ["1", "11", "1", "11"])
            self.assertIsNone(a.first_low_pair)

    def test_extension(self):
        a = replay("", 1)
        self.assertEqual((a.board.links, a.board.laps, a.first_low_pair), (91, 462, 12085))

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_independent_inputs(self):
        start = layout(1).cut-42
        ref = seed("00")
        for w in list(words(2))[1:]:
            z = seed(w)
            self.assertEqual((z.start, z.left, z.right), (42, ref.left, ref.right))
            self.assertEqual(z.data[:start+157], ref.data[:start+157])
            self.assertEqual(z.data[start+157:-234],
                             "".join(PACKETS[int(b)] for b in labels(w)[::-1]))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_raw_contact_and_quiet(self):
        for word in ("01", "11"):
            trial = replay(word)
            self.assertEqual((trial.board.stage, trial.board.contact), (14510, 141153))
            self.assertEqual((trial.board.links, trial.board.laps), (3442, 17638))
            self.assertEqual(trial.pending, "00" if word == "01" else "1100")
            self.assertEqual(trial.read, trial.pending)
            self.assertEqual(trial.first_low_pair, 458661 if word == "01" else None)
        toggled = replay("11", edit="contact")
        self.assertEqual(toggled.generated, 1)
        self.assertEqual(toggled.first_low_pair, 458661)
        self.assertEqual(toggled.commands[1][:2], (458607, "10"))

    def test_invalid_args(self):
        with self.assertRaises(ValueError):
            seed("2")
        with self.assertRaises(ValueError):
            layout(1, -1)
        with self.assertRaises(ValueError):
            replay("", edit="unknown")


if __name__ == "__main__":
    unittest.main()
