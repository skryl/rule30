import unittest

from research.general.lookup.selector import alarm, layout, replay
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.balance.hidden_tile_balance import PIN


class SelectorTest(unittest.TestCase):
    def test_input_positions(self):
        for k in range(6):
            m = layout(k)
            count = 1 << k
            self.assertEqual(len(m.template), (588*k + 972)*count + 169)
            self.assertEqual(m.time, (396*k + 660)*count + 85)
            self.assertGreater(m.pitch, m.boundary)
            t, z = "0"*count, "0"*k
            base = m.row(t, z)
            self.assertEqual(base.data, m.template[::-1].decode())

            def differences(table, address):
                r = m.row(table, address)
                return {i for i, (a, b) in enumerate(zip(base.data[::-1], r.data[::-1], strict=True))
                        if a != b}

            for j in range(count):
                self.assertEqual(differences(t[:j]+"1"+t[j+1:], z), {m.pins[j]})
            for j in range(k):
                self.assertEqual(differences(t, z[:j]+"1"+z[j+1:]), set(m.copies[j]))
                self.assertEqual(len(set(m.copies[j])), count)
            self.assertEqual(len(differences("1"*count, "1"*k)), (k+1)*count)

    def test_zero_and_one(self):
        for a in ("0", "1"):
            self.assertEqual(replay(a, "", backend="python")[-1], a)
            self.assertEqual(replay("01", a)[-1], a)

    def test_simultaneous(self):
        tables = tuple(f"{i:04b}" for i in range(16))
        for ring in (False, True):
            for i in range(4):
                _, bits = layout(2).read(tables, f"{i:02b}", ring=ring)
                self.assertEqual(bits, [t[i] for t in tables])

    def test_one_data_edit(self):
        m = layout(2)
        for i in range(4):
            row = m.row("0110", f"{i:02b}")
            for j in range(4):
                _, (r,) = sample(row, [(m.time, m.output, 1)], flip=(0, -m.pins[j]))
                self.assertEqual(int(r), int("0110"[i]) ^ (i == j))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_alarm(self):
        for a in ("0", "1"):
            _, t, j, hit = replay("01", a, stationary=True)
            self.assertEqual((t, j, hit), (177999, -194, a))
        x = alarm("01", "1")
        y = alarm("00", "1")
        self.assertEqual((x.start, x.left, x.right), (y.start, "01", "0"))
        self.assertEqual(sum(a != b for a, b in zip(x.data, y.data, strict=True)), 1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_four_bit_addresses(self):
        for i in range(16):
            self.assertEqual(replay("0110100110010110", f"{i:04b}")[-1], str(i.bit_count() % 2))

    def test_errors(self):
        for f, x in [("01", ""), ("12", "0"), ("100", "00"), ("01", "2")]:
            with self.assertRaises(ValueError):
                replay(f, x)
        with self.assertRaises(ValueError):
            layout(-1)
        with self.assertRaises(ValueError):
            layout(2).atlas([], "00")


if __name__ == "__main__":
    unittest.main()
