from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial, step
from research.two_six.log.two_six_log import LimitError
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_archive.two_six_valve_archive import TABLE, countdown, fixture, receive, transfer
from research.two_six.valve_dual.two_six_valve_dual import SYMBOL, command, compile_row, trace


class SixValveArchiveTest(TestCase):
    def test_physical_ports(self):
        cases = [(0, 960768, (2,)), (1, 570112, (5,)), (2, 44397312, (5, 3))]
        for y, expected, result in cases:
            src, dest, u, v = fixture(y)
            n = (dest-src)//3
            e = transfer(v, src, n, dest)
            t = v.now+e.flight.ticks+e.port.now
            self.assertEqual(t, expected)
            self.assertEqual(e.flight.carries, 1 if y else 2)
            self.assertEqual(e.flight.ticks, (1 << dest)*e.flight.carries)
            self.assertEqual(e.flight.row, after(v.row, e.flight.ticks))
            if y < 2:
                self.assertEqual(e.port.row, after(u.row, t-u.now))
            before, out = trace(u), trace(e.port)
            self.assertEqual(trace(v).raw(dest), 0)
            self.assertEqual(out.raw(dest), before.raw(src+2))
            self.assertEqual(tuple(out.letter(dest+3*j) for j in range(n)), result)
            self.assertEqual(out.letter(dest+3*n), 7)
            for j in range(1, 3*n):
                self.assertEqual(out.raw(dest+j), out.raw(src+j))
            self.assertEqual(command(out, TABLE, 1, dest), (2, "stay") if y else (3, "half"))

    def test_flight_all_earlier_taps(self):
        _, dest, _, v = fixture(0)
        for i in range(2, dest):
            for j in range(i):
                f = receive(v, i, j)
                self.assertEqual(f.row, after(v.row, f.ticks))
                self.assertEqual(f.row.read(v.taps[i]), v.row.read(v.taps[j]))
                self.assertEqual(f.ticks, (1 << i)*(1+(trace(v).raw(i) == trace(v).raw(j))))
                for p in range(i):
                    self.assertEqual(f.row.read(v.taps[p]), v.row.read(v.taps[p]))

    def test_register_oracle(self):
        for y in range(65):
            q, ds = initial(TABLE, State(0, 0, y))
            ordinary = step(TABLE, (q, ds))
            self.assertEqual(step(TABLE, ordinary)[0], 3)
            encoded = tuple(SYMBOL[d] for d in ds)
            low = (encoded[0] & 6) | (encoded[0] >> 2)
            copied = (SYMBOL.index(low),)+ds[1:]
            self.assertEqual(value(copied), 3**y if y else 4)
            pc, after_dec = step(TABLE, (ordinary[0], copied))
            if y:
                self.assertEqual(pc, 2)
                again, next_ds = step(TABLE, (pc, after_dec))
                self.assertEqual((again, value(next_ds)), (0, 3**(y-1)))
            else:
                self.assertEqual(pc, 3)

    def test_full_budget_is_explicit(self):
        row = compile_row(TABLE, State(0, 0, 0))
        with self.assertRaises(LimitError):
            next(countdown(row, 24))


def value(ds):
    return sum(d*6**i for i, d in enumerate(ds))
