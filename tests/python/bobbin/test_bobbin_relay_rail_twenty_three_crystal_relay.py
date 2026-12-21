from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_relay as relay
from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow_aligned import unscan
from research.general.orbits.orbits import sample


class CrystalRelayTest(unittest.TestCase):
    def test_prewind(self):
        for t in ("", "0", "2", relay.RELAY, relay.ISOLATE, 9*relay.Q):
            for w in ("", "001", relay.BRIDGE):
                self.assertEqual(relay.prewind(t, w), unscan(t, w)[1])

    def test_first_carry_and_control(self):
        tail = "011010010110001"
        for a, b, c in product((0, 1), repeat=3):
            z = (a+b+c)//2
            for initial, n, delta, t, d, pin in [
                (relay.isolate(a, b, c, tail=tail), 352, 199, 24, 149, 61),
                (relay.install(str(a), str(b), c, tail=tail).data[::-1], 16, 189, 10, 120, 51),
            ]:
                row = relay.board(initial)
                windows = [
                    (t, t-n-8, 1),
                    (d-85, d-85-n-pin+1, 1),
                    (d, d-n-delta-len(tail)+1, len(tail)),
                    (d+4, d+4-n-delta+2, 1),
                ]
                for edit in (None, (t, t-n-8)):
                    forced = z ^ int(edit is not None)
                    _, raw = sample(row, windows, flip=edit)
                    self.assertEqual(raw, [str(z), str(1-forced), tail[::-1], str(forced)])

    def test_live_pair(self):
        tail = "101100111001010"
        for a, b, c in product((0, 1), repeat=3):
            raw = relay.dual(a, b, tail)
            baseline = relay.dual(0, 0, tail)
            self.assertEqual(int(raw[::-1], 2) ^ int(baseline[::-1], 2), (a << 4) | (b << 5))
            _, low, high, restored, signal = relay.pair(a, b, c, tail=tail)
            self.assertEqual(restored, tail)
            self.assertEqual(int(high+low, 2), a+b+c)
            self.assertTrue(signal.startswith(relay.LABELS[(1+a+b+c) % 4]))

    def test_two_result_bits_drive_another_gate(self):
        tail = "1100101001"
        raw0, raw1 = [int(relay.toggle(e, tail)[::-1], 2) for e in (0, 1)]
        self.assertEqual(raw0 ^ raw1, 2)
        for a, b, c, e in product((0, 1), repeat=4):
            _, low, high, restored, signal = relay.pair(a, b, c, control=e, tail=tail)
            self.assertEqual(restored, tail)
            k = a+b+c
            self.assertEqual(int(high+low, 2), k)
            changed = k ^ e if k < 2 else k
            self.assertTrue(signal.startswith(relay.LABELS[(1+changed) % 4]))

    def test_plain(self):
        for x, y in [("01", "11"), ("101000", "011101"), ("10011111", "01100001")]:
            row = relay.install(x, y, carry=1)
            _, digits, carries = relay.read(row, len(x))
            self.assertEqual(int(carries[-1]+digits[::-1], 2), int(x, 2)+int(y, 2)+1)
        chain = relay.install("0101", "1010")
        _, digits, carries = relay.read(chain, 4, flip=(10, 10-16-8))
        self.assertEqual((digits, carries), ("1000", "0111"))

    def test_local_wiring(self):
        words = []
        for x, y in (("00", "00"), ("01", "01"), ("10", "00"), ("11", "11")):
            row = relay.install(x, y, shield=True)
            words.append(row.data[::-1])
            _, sums, carries = relay.read(row, len(x), shield=True)
            self.assertEqual(int(carries[-1]+sums[::-1], 2), int(x, 2)+int(y, 2))
        p = list(relay.cuts(2, True))[1][1]
        self.assertEqual(words[0][p:], words[1][p:])
        self.assertEqual(words[0][:p], words[2][:p])
        self.assertEqual(words[1][:p], words[3][:p])
        self.assertNotEqual(words[1][p:], words[3][p:])
