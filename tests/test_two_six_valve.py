from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State, advance
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import LimitError, Stream, bits, encode
from research.two_six.rail.two_six_rail import announce, window
from research.two_six.valve.two_six_valve import (Resume, ValveReader, code, evolve, install, observe,
                           plan, seek, snapshot)


class SixValveTest(TestCase):
    def test_every_literal_packet_and_starting_phase(self):
        for d in range(6):
            for x in (0, 1):
                packet = code(d, x)
                self.assertEqual(packet ^ code(d, 1-x), 2)
                west = int(format(packet, "017b")[::-1], 2)
                bit = (advance(west, 77, (1 << 17)-1) >> 16) & 1
                self.assertEqual(bit, d % (2 if x else 3) != 0)
                t = seek(65536, d, x)
                q = 65536
                for j in range(256):
                    self.assertEqual(seek(q, d, x), (t-j) % 256)
                    q = evolve(q, 1)
                self.assertEqual(q, 65536)

    def test_seed_and_reader(self):
        p = (("halt",),)
        row, t = install(p, State(0, 0, 0))
        # #eval Rail.Packed.patch (Valve.padded (Log.input p ⟨0,0,0⟩))
        self.assertEqual(row.data, "0000000000000000000000000000011110000001100100001100000000000000001")
        self.assertEqual(t, 7723)
        s = Stream(row)
        for u in (0, 63, 255, t, t+8192):
            v = window(s.orbit, u, 64)
            self.assertEqual(ValveReader(v).recover(), (p, 4, (0, (1,))))
            self.assertFalse(observe(v[:-1]))
        self.assertTrue(observe(v))

    def test_resume_against_original_writer(self):
        rows = [("incX", 3631497), ("incY", 1196577), ("decX", 3564725),
                ("decY", 814797), ("halt", 1610283)]
        for op, expected in rows:
            p = ((op, 0),) if op.startswith("inc") else (
                ((op, 0, 0),) if op.startswith("dec") else ((op,),))
            row, t = install(p, State(0, 0, 0))
            s = Stream(row)
            c = plan(s, t)
            u = t+c.elapsed
            f = Resume(snapshot(s, u))
            with patch("research.two_six.log.two_six_log.select", side_effect=AssertionError), \
                    patch.object(Stream, "dispatch", side_effect=AssertionError), \
                    patch.object(s.orbit, "bit", side_effect=AssertionError):
                show = f.mark(c)
                end = u+f.run(c)
            self.assertEqual(u+show.time, announce(s, t).time)
            self.assertEqual(end, expected)
            self.assertEqual(end, s.dispatch(t))
            self.assertEqual(s.orbit.word(t, 8), s.orbit.word(end, 8))
            self.assertEqual(snapshot(s, t, 17), snapshot(s, end, 17))

    def test_selector_drives_another_zero_test(self):
        for op in ("decX", "decY"):
            for x, y in ((1, 0), (0, 1)):
                p = ((op, 0, 0),)
                row, t = install(p, State(0, x, y))
                s = Stream(row)
                c = plan(s, t)
                u = t+c.elapsed
                armed = snapshot(s, u-77)
                self.assertEqual(armed.trigger(op == "decX"), snapshot(s, u))
                for selector, register in ((1, x), (0, y)):
                    reply = armed.trigger(selector)
                    self.assertEqual(reply.output, register == 0)
                    r = Resume(reply)
                    show = r.mark(c)
                    self.assertEqual(r.letter(show.time, c.address), 6)

    def test_physical_output_intervention_and_acceptance(self):
        p = (("decX", 0, 1), ("halt",))
        state = State(0, 0, 0)
        row, t = install(p, state)
        self.assertEqual(row.data,
                         "0000000000000000000000000000000000000000101101000001101000110010101001001000000000000000001")
        s = Stream(row)
        c = plan(s, t)
        u = t+c.elapsed
        self.assertEqual((t, u-77, u), (1462766, 1463010, 1463087))
        a = snapshot(s, u)
        self.assertEqual(a.output, 1)
        self.assertEqual(a.value ^ a.flip().value, 1 << 16)
        for r, q, stamp, letters in ((a, 1, 16404974, (6, 6)),
                                      (a.flip(), 0, 10375662, (6, 7))):
            f = Resume(r)
            display = f.mark(c)
            self.assertEqual(display, (stamp-u, q, 18, letters, 1 << 24))
            self.assertEqual(f.orbit.word(stamp-u, 24)[18:], bits(letters))
            for k in range((1 << c.address)-c.elapsed, display.time, 1 << c.address):
                self.assertNotEqual(f.orbit.word(k, 24)[18:], bits(letters))
        self.assertEqual(announce(s, t).time, 16404974)
        width = 10+3*(5+len(encode(p, initial(p, state))))
        self.assertEqual(width, 88)
        v = window(s.orbit, 16404974, width)
        self.assertFalse(observe(v[:-1]))
        self.assertEqual(ValveReader(v).inspect(), (1, 0))

    def test_limits(self):
        with self.assertRaises(ValueError):
            code(6, 0)
        with self.assertRaises(ValueError):
            seek(0, 0, 0)
        with self.assertRaises(LimitError):
            install((("halt",),), State(0, 0, 0), 12)
        p = (("incX", 0),)
        row, t = install(p, State(0, 0, 0))
        s = Stream(row)
        c = plan(s, t)
        a = snapshot(s, t+c.elapsed, 17)
        with self.assertRaises(LimitError):
            Resume(a).mark(c)
        with self.assertRaises(ValueError):
            snapshot(s, t, 16)
        self.assertFalse(observe("10000"))
