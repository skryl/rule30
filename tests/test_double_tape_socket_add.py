import unittest

from research.double_tape.cascade.double_tape_cascade import compile_body
from research.double_tape.socket_add.double_tape_socket_add import HELPER, certificates, install, replay, scale
from research.double_tape.rhythm.double_tape_rhythm import feedback
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import packed


class UnitTransferTests(unittest.TestCase):
    def test_tables(self):
        certificates()
        self.assertEqual(scale(0), 4096)
        self.assertEqual(scale(1), 2**23)

    def test_low_cases_and_clear(self):
        for b in range(4):
            on = install(b, 0)
            off = install(b, 1)
            self.assertEqual(on.unmarked, off.unmarked)
            self.assertEqual(on.endpoint, 5521)
            self.assertEqual((on[5521], off[5521]), (0, 1))
            self.assertEqual((on[off.endpoint], off[off.endpoint]), (1, 0))
            self.assertEqual(replay(off).after, b)
            self.assertEqual(replay(on).after, (b+1) % 4)
            feedback(on.prefix(5521), 0, a=on.floor-9)

    def test_arbitrary_width(self):
        for k in (1, 2, 5, 15):
            b = 4**k-1
            active = replay(install(b, 0, k))
            idle = replay(install(b, 2, k))
            self.assertEqual(active.carries, (1,)*k+(0,))
            self.assertEqual(idle.carries, (0,)*(k+1))
            self.assertEqual((active.after, idle.after), (b+1, b))
            wrap = replay(install(4**(k+1)-1, 0, k))
            self.assertEqual(wrap.after, 0)
            self.assertEqual(wrap.carries, (1,)*(k+1))

    def test_untouched_future_basis(self):
        k = 4
        b = 431
        on, off = install(b, 0, k), install(b, 1, k)
        x, y = on.prefix(13000), off.prefix(13000)
        lo = on.floor-10
        self.assertEqual([lo+i for i, (p, q) in
                          enumerate(zip(cone(x, lo, 13000), cone(y, lo, 13000))) if p != q],
                         [5521])
        windows = [(5910, 5910+166, 16), (5922, 5922+lo, 182-lo),
                   (5930, 5930+on.floor, 16*k), (5930, 5930+166, 2)]
        _, u = sample(x, windows, "python")
        _, v = sample(y, windows, "python")
        self.assertEqual(u[:3], v[:3])
        self.assertEqual((u[3], v[3]), ("11", "01"))
        self.assertEqual(packed(u[0]), HELPER)
        self.assertEqual(packed(u[2]), compile_body(4**k-1-b//4, k))
