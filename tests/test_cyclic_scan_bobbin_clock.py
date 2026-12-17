import itertools
import unittest

from research.cyclic.scan_bobbin_circuit import cyclic_scan_bobbin_circuit as c
from research.cyclic.scan_bobbin_clock import cyclic_scan_bobbin_clock as clock
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan


class ClockTests(unittest.TestCase):
    def test_entire_raw_orbit(self):
        for n in (0, 1, 3, 12):
            frames = clock.lap(n, 4)
            self.assertEqual(len(frames[0].tape), 120+170*n)
            self.assertEqual(frames[1].tape, frames[8].tape)
            self.assertEqual(frames[8].time-frames[1].time, 850+1190*n)
            for frame in frames:
                self.assertGreater(frame.state.ones.count(4), 0)
                self.assertGreater(frame.state.ones.count(3), 0)

    def test_single_generated_edit(self):
        off, on = (clock.launch('x', {'x': bit}) for bit in (False, True))
        self.assertEqual(off.time, 172200)
        self.assertEqual(on.time, off.time)
        self.assertEqual(len(on.tape), 1800)
        self.assertEqual(off.tape, on.tape[:64]+'0'+on.tape[65:])
        self.assertEqual(on.tape[64], '1')
        self.assertEqual(clock.check(off.tape), 3620)
        self.assertIsNone(clock.check(on.tape))
        self.assertEqual(list(c.generations(off.tape, 29))[-1], (3619, '0'))
        self.assertTrue(all(c.follow(off, 3619)))

    def test_exact_stencil(self):
        for k in range(8):
            for symbols in itertools.product('01', repeat=k):
                binary = ''.join(symbols)
                encoded = clock.literal(binary)
                self.assertEqual(len(encoded), 15*k+k % 5)
                self.assertEqual(scan(0, encoded), scan(0, binary))
                for j in range(k):
                    self.assertEqual(encoded[15*j+(j+2) % 5+3], binary[j])
                a, b = (list(c.generations(w, 1))[-1] for w in (binary, encoded))
                self.assertEqual(a.tape, b.tape)
                self.assertEqual(a.time % 5, b.time % 5)

    def test_equivalent_board_construction(self):
        for b in (False, True):
            gs = clock.control('x')
            assignment = {'x': b}
            self.assertEqual(clock.board(gs, assignment), c.draw(c.compile_list(gs), assignment))


if __name__ == '__main__':
    unittest.main()
