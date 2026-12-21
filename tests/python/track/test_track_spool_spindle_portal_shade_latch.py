from itertools import product
from unittest import TestCase

from research.track.spool.spindle_portal_shade_latch import (
    PARTS, compile_all, index, install, position, replay, state,
)


class LatchTest(TestCase):
    def test_synchronized_compiler(self):
        slots = compile_all()
        self.assertEqual(len(slots), 256)
        for word, program in enumerate(slots):
            self.assertLessEqual(len(program), 8)
            self.assertEqual(sum(PARTS[k].width for k in program), 68)
            self.assertEqual(sum(len(PARTS[k].trace) for k in program), 47)
            table = "0123"
            for k in program:
                table = "".join(PARTS[k].action[int(b)] for b in table)
            self.assertEqual(index(table), word)

    def trace(self, data, code, swap=False, flip=None):
        _, pair, windows = replay(data, code, swap, flip=flip)
        q = min(3, data.count("1"))
        self.assertEqual(pair, f"{q >> 1}{1-(q & 1)}")
        if swap:
            q = 2*(q & 1)+(q >> 1)
        self.assertEqual(len(windows), len(code)+1)
        self.assertEqual(state(windows[0]), q)
        for j, table in enumerate(code):
            if flip and j == flip[0]:
                q ^= 1 << flip[1]
            q = int(table[q])
            self.assertEqual(state(windows[j+1]), q)
        return tuple(map(state, windows))

    def test_every_map_and_input(self):
        for word in product("0123", repeat=4):
            code = ["".join(word)]
            for data in ("000", "100", "011", "111"):
                with self.subTest(code=code, data=data):
                    self.trace(data, code)

    def test_exact_input_wiring(self):
        code = ["0132", "0213", "1302"]
        base = install("00000", code)
        self.assertEqual((base.left, base.right), ("0", "0"))
        self.assertEqual(base.start, 1-224-713*5-68*3)
        self.assertEqual(position(5, 3), (161+495*5+47*3, 161+495*5+47*3+base.start+4))
        for i in range(5):
            edited = install("0"*i+"1"+"0"*(4-i), code)
            differences = {-base.start-j for j, (x, y) in enumerate(zip(base.data, edited.data))
                           if x != y}
            n = 22+713*i
            self.assertTrue(differences)
            self.assertTrue(all(n <= j < n+713 for j in differences))

    def test_repeated_route_and_raw_edits(self):
        code = ["0213", "1302", "0132", "2301", "0213"]
        for data, swap in product(("", "0", "10", "11", "10101", "1111010"), (False, True)):
            ordinary = self.trace(data, code, swap)
            for k, bit in product(range(len(code)), range(2)):
                trial = self.trace(data, code, swap, (k, bit))
                self.assertEqual(ordinary[:k+1], trial[:k+1])
                self.assertNotEqual(ordinary[-1], trial[-1])
