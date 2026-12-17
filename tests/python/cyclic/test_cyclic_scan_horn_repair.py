import unittest

from research.general.branches.branch import INVERSE_EXE
from research.cyclic.scan_horn_repair.cyclic_scan_horn_repair import (
    BOOK, FLAG, POP, REPORT, RULES, commands, edits, encode, first, payload, replay, source,
)
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ALTERNATE, ARRIVE, advance, expand, packet
from research.general.orbits.orbits import EXE


def three_spins(bits):
    # At each protected command contact the nineteen west sites are
    # 327684. Preserve all eastern material as the port travels.
    for suffix in (0, (1 << 96)-1, 0x31d3a2389bcdef04102):
        v = (suffix << 9) | int(bits[::-1], 2)
        for _ in range(3):
            v = 327684 | v << 19
            for _ in range(13):
                v ^= v >> 1 | v >> 2
        yield v


class HornRepair(unittest.TestCase):
    def test_original(self):
        self.assertEqual(RULES, (encode("10"), FLAG, FLAG, "", FLAG, FLAG, FLAG, ""))
        for p in (0, 1, 4, 11):
            for b in (0, 1):
                a = first(p)
                rows = list(source(p, b, a+81))
                original = "1"+"0"*(2*p+1-b)
                self.assertEqual(rows[0][1], "10000000")
                for j in range((a+80)//4):
                    self.assertEqual(rows[4*j][0], encode(original))
                    if j % 2 and original[0] == "1":
                        self.assertEqual((b, 4*j, original), (1, a, "10"))
                        break
                    push = "10" if original[0] == "1" else ""
                    original = original[1:]+push
                else:
                    self.assertFalse(b)

    def test_edited_queue(self):
        for p in (0, 1, 3, 27):
            a = first(p)
            rows = list(source(p, 1, a+130))
            self.assertEqual(rows[a], ("10000000", FLAG))
            self.assertEqual(rows[a+8], (FLAG, ""))
            for e in (a, a+10, a+14, a+50):
                alt = list(source(p, 1, a+130, e))
                self.assertEqual(alt[:e], rows[:e])
                self.assertEqual(rows[e][1], FLAG)
                self.assertEqual(alt[e][1], "0010" if e == a else "")
                self.assertEqual([k for k, ((_, u), (_, v)) in enumerate(zip(rows, alt)) if u != v],
                                 [a, a+9] if e == a else [e])
                if e == a:
                    self.assertEqual(alt[a+8][0], "0010")
                    self.assertEqual(alt[a+9][1], "")
                    self.assertEqual(alt[a+10][1], FLAG)
                for n in range(1, 30):
                    j = a+8+4*n
                    if j > e:
                        self.assertEqual(alt[j][0], FLAG*n)
                        self.assertEqual(rows[j][0], FLAG*(n+1))

    def test_all_physical_commands(self):
        for p in (0, 2, 13):
            a = first(p)
            for b, e in ((0, None), (1, None), (1, a), (1, a+10), (1, a+30)):
                phase = 1 if b else 4
                for k, (w, push) in enumerate(source(p, b, a+65, e)):
                    self.assertEqual(packet(phase)[5], w[0])
                    for d, op in enumerate(commands(p, k)):
                        pre, post, alt = BOOK[op]
                        top = advance(pre, phase)
                        if d == 3:
                            bits = list(packet(phase))
                            if k == e:
                                self.assertEqual("".join(bits[4:8]), FLAG)
                                for i in edits(p, b, e):
                                    bits[i] = str(1-int(bits[i]))
                                self.assertEqual("".join(bits[4:8]), "0010" if k == a else "0001")
                                top = 4 if k == a else 1
                                for v in three_spins("".join(bits)):
                                    self.assertEqual(bin(v)[2:][::-1][:len(packet(top))], packet(top))
                            self.assertEqual(payload("0000000"+"".join(bits)), push)
                            self.assertEqual(bits[3] == "0", bool(push))
                            self.assertEqual("".join(bits[4:8]) == FLAG, "11" in push)
                        self.assertEqual(len(expand(pre)) == 5 and top == 0, d == 4 and push == FLAG)
                        phase = advance(post, (ALTERNATE if alt else ARRIVE)[top])

    def test_validation(self):
        for bad in ((0, 1, 2), (0, 1, 13), (0, 0, 4), (3, 1, 14)):
            with self.assertRaises(ValueError):
                edits(*bad)
        with self.assertRaises(ValueError):
            replay(0, 1, 4, edit=4)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_literal_intervention(self):
        true = replay(0, 1, 5, right="01011")
        nick = replay(0, 1, 5, right="01011", edit=4)
        self.assertEqual(true.alarms, (4*POP+REPORT,))
        self.assertEqual(nick.alarms, ())
        self.assertEqual(true.outputs[-1], FLAG)
        self.assertEqual(nick.outputs[-1], "0010")
        self.assertEqual(true.heads, nick.heads)


if __name__ == "__main__":
    unittest.main()
