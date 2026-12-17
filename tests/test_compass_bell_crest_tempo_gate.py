import unittest
from itertools import product

from research.compass_bell.crest_tempo_gate import compass_bell_crest_tempo_gate as g
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE


class GateTest(unittest.TestCase):
    def test_nand(self):
        for s, b, suffix in product(range(2), range(2), range(8)):
            x = (suffix << 26)+(g.REGISTERS[s] << 16)+g.PACKETS[b]
            tone = 0
            for t in range(9):
                tone |= (x & 3) << (2*t)
                x ^= (x >> 1) | (x >> 2)
            self.assertEqual(tone, 0x33363)
            self.assertEqual(x % 1024, g.REGISTERS[1-(s & b)])
        self.assertEqual(g.PACKETS[0] ^ g.PACKETS[1], 1 << 15)
        self.assertEqual(g.REGISTERS[0] ^ g.REGISTERS[1], 1 << 8)

    def test_scan(self):
        for k in range(10):
            for word in map("".join, product("01", repeat=k)):
                state = 1
                readings = []
                for i, b in enumerate(map(int, word)):
                    if state:
                        readings.append(i)
                    state = 1-(state & b)
                if state:
                    readings.append(k)
                self.assertEqual(readings, list(g.scan(word)))

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_repeat(self):
        for s in range(2):
            for n in (0, 1, 2998, 2999):
                end = g.repeat(3000, state=s, command=n)
                self.assertEqual(end.state, s ^ (s ^ (n % 2)))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs fast orbit and stripe tools")
    def test_scan_alarm(self):
        for word in ("", "0", "1", "0101101", "10110"):
            r = g.replay(word)
            self.assertEqual(r.first, 6287+689*len(word) if len(word) in g.scan(word) else None)
            for i in range(len(word)):
                v = word[:i]+str(int(word[i]) ^ 1)+word[i+1:]
                m = g.replay(word, command=i)
                self.assertEqual(m.state, int(len(word) in g.scan(v)))
                g.replay(word, control=i)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs fast orbit and stripe tools")
    def test_single(self):
        for n in (0, 1, 9, 48):
            x, y = [g.finite(c+"1"*n) for c in "01"]
            changed = [x.start+i for i in range(len(x.data)) if x.data[i] != y.data[i]]
            self.assertEqual(changed, [963+107*(n+1)])
            a, b = [g.replay(c+"1"*n) for c in "01"]
            self.assertNotEqual(a.state, b.state)
            self.assertNotEqual(a.first, b.first)

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_cyclic(self):
        for w in ("0", "1", "01", "101", "011010"):
            for s in (0, 1):
                r = g.cyclic(w, 370, s)
                changed = g.cyclic(w, 370, s, command=368)
                self.assertEqual(r.steps, changed.steps)
        self.assertEqual(g.loop_prefix("1", 50)[-793:], g.stock())
