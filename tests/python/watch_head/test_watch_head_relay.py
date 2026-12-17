import unittest

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, words
from research.watch_head.beacon import watch_head_beacon as beacon
from research.watch_head.relay import watch_head_relay as relay
from research.watch_head.rom import watch_head_rom as rom


class Relay(unittest.TestCase):
    def test_slots(self):
        p = Program(("", "10", "0"))
        bits = relay.compile_bits(p, 1)
        self.assertEqual(bits, "00000000"+"10101100"+"01000000")
        self.assertEqual(relay.encode("10", 8), "1"*8+"0"*8)
        with self.assertRaises(ValueError):
            relay.compile_bits(p, 3)
        with self.assertRaises(ValueError):
            relay.compile_bits(p, 0, 1)

    def test_all_saved_taps(self):
        for i in range(1, 6):
            c = beacon.clock(i)
            for t in (0, 1, 2, 31, 124):
                times = tuple(t+257*j*j for j in range(i))
                for data in c.order:
                    z = relay.tune(times, data)
                    self.assertEqual(data, "".join(c.order[(c.phase[z]+u) % c.period][j]
                                                   for j, u in enumerate(times)))
                    self.assertEqual(z[:-1], relay.tune(times[:-1], data[:-1]))

    @unittest.skipUnless(EXE.is_file(), "native replay of the 43,934 tick cone")
    def test_three_actual_crossings(self):
        records = {b: relay.crossing(b)[1] for b in words(3) if len(b) == 3}
        for u in records:
            for v in records:
                if u != v:
                    k = next(i for i in range(3) if u[i] != v[i])
                    x, y = records[u][k], records[v][k]
                    self.assertEqual(x[0], y[0])
                    self.assertNotEqual(x[1], y[1])
                    self.assertEqual((x[2], y[2]), (u[k], v[k]))

    def test_every_short_program(self):
        self.assertEqual(len(set(relay.octets())), 256)
        for i, z in enumerate(relay.octets()):
            x, decisions = z+(1 << 20), ""
            for t in range(1, 513):
                x ^= x >> 1 | x >> 2 | (3 << 19)
                if t < 240 and t % 30 == 1:
                    self.assertFalse(x & 2)
                if t < 240 and t % 30 == 2:
                    decisions += str(x & 1)
            self.assertEqual(x, z+(1 << 20))
            self.assertEqual(decisions, rom.bits(i, 8))

    @unittest.skipUnless(EXE.is_file(), "all 256 ordinary returned trajectories")
    def test_all_octets_native(self):
        for i in range(256):
            _, events = relay.dense(rom.bits(i, 8))
            self.assertEqual(events[:8], events[8:])

    def test_corrected_stream(self):
        for h, e, offsets in ((9, 13, (0, 30, 330)), (18, 33, (0, 90, 120, 120000))):
            for j in (0, 1, 2, 3, 5, 11, 200):
                for w in words(3):
                    if not w:
                        continue
                    for v in words(2):
                        current = rom.launch(j, w)
                        nxt = rom.launch(j+1, w[1:]+v)
                        a, b = (offsets[k % len(offsets)] for k in (j, j+1))
                        n = (current << e)+(1 << h)+a
                        args = [rom.bits(c, rom.span(v)) if v else "" for c in rom.counts(v)]
                        delay = relay.adjust(n, h, offsets, *args)
                        self.assertEqual(delay, ((nxt-current) << e)+b-a)

    def test_unrestricted_table(self):
        for p in (Program(("10", "11")), Program(("0", "", "11", "1", "010"))):
            for mark in range(len(p.rules)):
                for w in words(2):
                    events = relay.compare(p, mark, w, 6)
                    size = len(relay.compile_bits(p, mark))//len(p.rules)
                    expected = list(p.states(w, 6))
                    self.assertEqual([event.mark for event in events[::size]],
                                     [q == mark and y.startswith("1") for q, y in expected])
                    self.assertEqual([event.head for event in events[::size]],
                                     [y[:1] for _, y in expected])

    @unittest.skipUnless(EXE.is_file(), "short selector and full upper ROM together")
    def test_same_row(self):
        p = Program(("01",))
        track = relay.compile_bits(p, 0)
        x = relay.dense_seed(track, relay.unit(8))
        commands = relay.compare(p, 0, "1", 0)
        offsets = tuple(30*i for i in range(8))
        w, queries = "1"*8, []
        for j, cmd in enumerate(commands):
            s = rom.launch(j, w)
            t = 1+512*(s % 15)+offsets[j]
            n = 256+512*s+offsets[j]
            queries.append((t, n, cmd))
            w = w[1:]+cmd.data
        windows = sorted((t+k, t+k-20, 1 if k else len(x.data)) for t, _, _ in queries
                         for k in (0, 1))
        _, data = sample(x, windows)
        values = {t: b for (t, _, _), b in zip(windows, data, strict=True)}
        for t, n, cmd in queries:
            row = Row(values[t], -20)
            measured = relay.observe(row, values[t+1] == "1", n, 8, offsets)
            self.assertEqual(measured, cmd)
