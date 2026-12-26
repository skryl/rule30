from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_port as port
from research.general.lamp_stop import quint_wire as wire
from research.general.orbits.orbits import EXE, first


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class DuetPort(TestCase):
    jobs = tuple(wire.parse(s) for s in ("XOR:1", "XOR:1"))

    def test_common_site(self):
        for bits in ("0", "1"):
            for p in (0, 1):
                for q in (0, 1):
                    r = port.observe(bits, p, q, self.jobs)
                    bit = "1" in bits or (p & q)
                    self.assertEqual(r.site, 36)
                    self.assertEqual(r.registers, "101" if bit else "010")
                    self.assertEqual(r.generated, "01" if bit else "10")
                    self.assertEqual(int(r.sum_bits, 2), int(bits)+(p & q))
                    self.assertEqual(r.control, 1-(p & q))

    def test_instruction_fork(self):
        a = port.observe("", 1, 1, self.jobs)
        b = port.observe("", 1, 1, self.jobs, flip_pin=True)
        c = port.observe("", 1, 1, self.jobs, flip_command=0)
        self.assertEqual((a.registers, a.generated, a.sum_bits), ("101", "01", "0001"))
        self.assertEqual((b.registers, b.generated, b.sum_bits), ("010", "10", "1001"))
        self.assertEqual((c.registers, c.generated, c.sum_bits), ("110", "00", "0001"))
        self.assertEqual(a.sum_tick-a.event, 624)
        self.assertGreater(a.sum_tick, a.event+90+522)
        d = port.observe("", 0, 1, self.jobs, flip_pin=True)
        self.assertEqual((d.registers, d.sum_tick-d.event, d.sum_bits), ("101", -8, "0000"))

    def test_patches(self):
        for p, q, l, h in [(0, 1, -3602, -2840), (1, 0, -5128, -4366)]:
            u = port.prepare(1, 1, 1, self.jobs)
            x = u.install("0")
            y = port.prepare(1, p, q, self.jobs).install("0")
            self.assertEqual(x.start, y.start)
            delta = [x.start+i+u.shift for i, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                     if a != b]
            self.assertTrue(delta)
            self.assertTrue(all(l <= i <= h for i in delta))

    def test_control(self):
        for d, expected in [(0, "10"), (5, "11")]:
            u = port.observe("", 1, 1, self.jobs, offset=d)
            v = port.observe("", 1, 1, self.jobs, offset=d, flip_control=True)
            self.assertEqual((u.actions, v.actions), (expected, "10" if d else "00"))
            self.assertEqual((int(u.sum_bits, 2), u.registers), (d, "101"))
            self.assertEqual((u.sum_bits, u.registers), (v.sum_bits, v.registers))

    @skipUnless(environ.get("RULE30_DIAL_WIDE") == "1", "set RULE30_DIAL_WIDE=1")
    def test_all_offsets(self):
        for d in range(16):
            r = port.observe("1", 1, 1, self.jobs, offset=d)
            self.assertEqual(int(r.sum_bits, 2), (d+1) % 16)

    @skipUnless(environ.get("RULE30_DIAL_WIDE") == "1", "set RULE30_DIAL_WIDE=1")
    def test_unchanged_magnitude(self):
        for m in (0, 5):
            w = "1"*m
            a = port.observe(w, 0, 1, self.jobs, offset=0)
            b = port.observe(w, 1, 1, self.jobs, offset=0)
            self.assertEqual((a.event, a.sum_bits), (b.event, b.sum_bits))
            self.assertEqual(b.sum_tick-a.sum_tick, 1792)
            self.assertEqual((a.actions, b.actions), ("10", "11") if m else ("00", "10"))

    @skipUnless(environ.get("RULE30_PORT_ALARM") == "1", "set RULE30_PORT_ALARM=1")
    def test_dock(self):
        r = port.observe("", 1, 1, self.jobs, alarm=True)
        self.assertEqual(r.hits, (r.detector,))
        x = port.prepare(0, 1, 1, self.jobs, True).install("")
        self.assertEqual(first(x, port.dock.MARKER[:64], r.detector,
                               site=port.dock.SITE)[1], r.detector)
        for flip in ({"flip_pin": True}, {"flip_command": 0}):
            self.assertFalse(port.observe("", 1, 1, self.jobs, alarm=True, **flip).hits)


if __name__ == "__main__":
    main()
