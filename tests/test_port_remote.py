from itertools import product
import unittest

from research.general.orbits.orbits import EXE, sample
from research.general.port_remote.port_remote import (certify, delay, encode, flight, flight_layout, incoming, receive,
                         relay, relay_layout, replay)
from research.general.port_write.port_write import GATE, bits, periodic
from research.general.rule30.rule30 import Row
from research.watch_head.mux.watch_head_mux import seed as command_field


class PortRemoteTests(unittest.TestCase):
    def test_certificates(self):
        certify()

    def test_four_independent_cells(self):
        n = delay(1)
        first = encode("0000", payload="1011")
        low, period = periodic((), GATE)
        self.assertEqual(first.left, period)
        self.assertEqual(first.right, "0")
        self.assertEqual(first.data[:len(low)], low[::-1])
        self.assertEqual(first.data[-4:], "1011")
        for i, site in enumerate((1-n, 9-n, n+15, n+16)):
            word = "0"*i + "1" + "0"*(3-i)
            other = encode(word, payload="1011")
            self.assertEqual((first.start, first.left, first.right, len(first.data)),
                             (other.start, other.left, other.right, len(other.data)))
            changed = [first.start+j for j, (a, b) in
                       enumerate(zip(first.data, other.data)) if a != b]
            self.assertEqual(changed, [site])
            self.assertEqual((first[site], other[site]), (0, 1))

    def test_all_selectors(self):
        for a, b, c, d in product(range(2), repeat=4):
            inputs = f"{a}{b}{c}{d}"
            with self.subTest(inputs=inputs):
                r = replay(inputs, payload="1011101", backend="python")
                self.assertEqual((r.write, r.echo, r.trigger, r.answer),
                                 (1-a*b, 1-a*b, 8184, d if a and b else c))

    def test_one_write(self):
        for c, d in product(range(2), repeat=2):
            r = replay(f"00{c}{d}", flip=True, backend="python")
            self.assertEqual((r.write, r.echo, r.trigger, r.answer), (1, 0, 8184, d))

    def test_longer_gap_and_payload(self):
        for flip in (False, True):
            r = replay("0001", 2, "1"*71, "python", flip=flip)
            self.assertEqual((r.trigger, r.answer), (16376, int(flip)))

    def test_left_phase(self):
        a, b = encode("0010", 13), encode("1111", 26)
        for i in range(b.start-50, b.start):
            self.assertEqual(a[i], b[i])

    def test_receiver(self):
        for tick in (0, 1, 89):
            for bit in (0, 1):
                self.assertEqual(receive([0]*tick + [1]*45 + [bit, 1-bit]),
                                 (tick, bit))
        for early in ([], [0]*100, [1]*45):
            with self.assertRaises(ValueError):
                receive(early)

    @unittest.skipUnless(EXE.is_file(), "needs native orbit runner")
    def test_native_replay(self):
        for flip in (False, True):
            r = replay("0010", flip=flip)
            self.assertEqual((r.trigger, r.answer), (8184, 1-int(flip)))

    def test_invalid(self):
        for args in [("000",), ("0102",), ("1000", 0), ("0101", -3),
                     ("0010", 1, "abc")]:
            with self.assertRaises(ValueError):
                encode(*args)
        with self.assertRaises(ValueError):
            replay("1010", flip=True)


class RelayTests(unittest.TestCase):
    def test_finite_seed(self):
        pairs = ("01", "10", "11")
        base = relay_layout("0000", pairs)
        n = 1 << 108
        self.assertEqual(base.delay, n)
        self.assertEqual(base.start, -n-185)
        sites = (-n, 8-n, n+13, n+14)
        for i in range(4):
            row = relay_layout("0"*i + "1" + "0"*(3-i), pairs)
            self.assertEqual((row.span, row.start), (base.span, base.start))
            self.assertEqual((row[row.start-1], row[n+21], row[12-n], row[n+11]),
                             (0, 0, 0, 0))
            self.assertEqual((row[11-n], row[n+20]), (1, 1))
            support = list(range(row.start, 12-n)) + list(range(n+12, n+21))
            self.assertEqual([j for j in support if base[j] != row[j]], [sites[i]])
            self.assertEqual((base[sites[i]], row[sites[i]]), (0, 1))

    def test_chain(self):
        for a, b, c, d in product(range(2), repeat=4):
            for pairs in product(("00", "01", "10", "11"), repeat=2):
                r = relay(f"{a}{b}{c}{d}", pairs)
                p = 1-(c if a*b else d)
                self.assertEqual((r.write, r.echo, r.answer), (1-a*b, 1-a*b, p))
                for i, event in enumerate(r.events):
                    self.assertEqual(event.address, p)
                    self.assertEqual(event.old, pairs[i])
                    self.assertEqual(event.written[1-p], pairs[i][1-p])
                    self.assertNotEqual(event.written[p], pairs[i][p])
                    self.assertEqual(event.sent, int(event.written[p]))
                    self.assertEqual((event.tick, event.site_b), (r.layout.delay+110+16*i, -22-8*i))
                    p = event.sent
        self.assertEqual(relay("0000", ()).events, ())

    def test_actual_cones_from_arrival(self):
        # Use the ordinary orbit simulator beyond the analytically known
        # arrival window. Vary both outside continuations, including the
        # part discarded by the compressed implementation at launch.
        pairs = ("10", "11", "00", "01")
        for inputs in ("0000", "0010", "0001", "0011", "1101", "0110"):
            for flip in (False, True) if inputs[:2] == "00" else (False,):
                r = relay(inputs, pairs, flip=flip)
                row = r.layout
                raw = bits(row.near, row.span) + bits(incoming(row.packet, 128, 73), 73)
                checks = [(14, -2, str(r.write)), (98, -15, "0"+str(r.answer))]
                for e in r.events:
                    tick = e.tick-row.delay
                    j = e.site_b
                    checks.extend([(tick-12, j-12, e.old[1]),
                                   (tick-12, j-10, e.old[0]),
                                   (tick-3, j-3, e.old[1]),
                                   (tick-3, j-1, e.old[0]),
                                   (tick, j, e.written[1]+str(e.address)+e.written[0]),
                                   (tick+4, j-1, "0"+str(e.sent))])
                windows = [(t, j, len(s)) for t, j, s in checks]
                for left, right in (("0", "0"), ("110010", "1011")):
                    _, actual = sample(Row(raw, 12-row.span, left, right), windows, "python",
                                       flip=(14, -2) if flip else None)
                    self.assertEqual(actual, [s for _, _, s in checks])

    def test_early_edit(self):
        pairs = ("10", "11", "00", "01")
        for c, d in product("01", repeat=2):
            inputs = "00"+c+d
            normal = relay(inputs, pairs)
            edited = relay(inputs, pairs, flip=True)
            self.assertEqual((normal.answer, edited.answer), (1-int(d), 1-int(c)))
            self.assertEqual((edited.write, edited.echo), (1, 0))
            self.assertEqual([e.old for e in edited.events], list(pairs))
            if c != d:
                self.assertEqual(edited.events, relay(inputs, pairs, flip_answer=True).events)
            else:
                self.assertEqual(edited.events, normal.events)

    def test_changed_record_reused(self):
        pairs = ("10", "00", "11", "01")*4
        for inputs in ("0001", "1110"):
            before = relay(inputs, pairs).events
            for i, event in enumerate(before[:-1]):
                for field in ("A", "B"):
                    after = relay(inputs, pairs, flip_record=(i, field)).events
                    chosen = field == "AB"[event.address]
                    self.assertEqual(after[:i], before[:i])
                    self.assertEqual(after[i].written, event.written)
                    self.assertEqual(after[i+1].address, event.sent ^ chosen)
                    self.assertEqual(after[i+1].written == before[i+1].written, not chosen)
                    self.assertEqual([e.old for e in after], list(pairs))

    def test_invalid(self):
        for inputs, pairs in (("01", ()), ("0000", ("10", "1")), ("0001", ("02",))):
            with self.assertRaises(ValueError):
                relay_layout(inputs, pairs)
        for opts in (dict(flip_record=(1, "A")), dict(flip_record=(0, "Z")),
                     dict(flip_answer=True, flip=True)):
            with self.assertRaises(ValueError):
                relay("0000", ("11",), **opts)
        with self.assertRaises(ValueError):
            relay("1100", ("00",), flip=True)


class FlightTests(unittest.TestCase):
    def test_layout(self):
        ground = command_field(0, ())
        for k in (1, 2, 5):
            pairs = ("01", "10")
            first = flight_layout("0011", pairs, k)
            n = 16*k
            self.assertEqual(first.data[-2*n-3:], "0"*(2*n)+"100")
            self.assertEqual((first[n], first[n+3], first.right), (1, 0, "0"))
            self.assertEqual(len(first.left), 1784)
            for j in range(first.start-1784, first.start):
                self.assertEqual(first[j], ground[j-2-8*k])
            for site, inputs in ((n+1, "1011"), (n+2, "0111")):
                other = flight_layout(inputs, pairs, k)
                self.assertEqual((other.start, other.left), (first.start, first.left))
                changed = [first.start+i for i, (x, y) in enumerate(zip(first.data, other.data))
                           if x != y]
                self.assertEqual(changed, [site])

    def test_selection_and_control(self):
        pairs = ("10", "01", "10", "00", "01")
        for a, b, c, d in product(range(2), repeat=4):
            inputs = f"{a}{b}{c}{d}"
            normal = flight(inputs, pairs, backend="python")
            changed = flight(inputs, pairs, backend="python", flip=True)
            self.assertEqual(normal.write, 1-a*b)
            self.assertEqual(changed.write, normal.write)
            self.assertEqual(normal.events[0].sent, 1-(d if a*b else c))
            self.assertEqual(changed.events[0].sent, 1-(c if a*b else d))
            differs = True
            for i, (x, y) in enumerate(zip(normal.events, changed.events)):
                self.assertEqual(x.old, y.old)
                self.assertEqual(x.address != y.address, differs)
                self.assertEqual(x.written[0] != y.written[0], differs)
                self.assertEqual(x.written[1] != y.written[1], differs)
                self.assertEqual((x.tick, x.site_b), (28+16*i, -5-8*i))
                differs &= x.old[0] != x.old[1]

    def test_periodic_supply(self):
        # Exercise commands initially far beyond the compiled patch.
        first = flight("1101", extra=300, backend="python")
        other = flight("1101", extra=300, backend="python", flip=True)
        self.assertEqual(len(first.events), 301)
        for x, y in zip(first.events, other.events):
            self.assertEqual((x.old, y.old), ("01", "01"))
            self.assertEqual((x.address, x.sent), (y.sent, y.address))
            self.assertNotEqual(x.written, y.written)

    def test_fixed_phase_and_long_gap(self):
        x = flight_layout("1101")
        y = flight_layout("1101", k=224)
        for i in range(y.start-1784, y.start):
            self.assertEqual(x[i], y[i])
        later = flight("1101", k=224, backend="python")
        self.assertEqual((later.arrival, later.write, later.events[0].sent), (3584, 0, 0))

    @unittest.skipUnless(EXE.is_file(), "needs native orbit runner")
    def test_native(self):
        for flip in (False, True):
            trace = flight("0110", k=3, flip=flip)
            self.assertEqual((trace.arrival, trace.write, trace.events[0].sent),
                             (48, 1, int(flip)))

    def test_invalid(self):
        for args in (("101",), ("0002",), ("1110", ("?",)), ("1110", (), 0)):
            with self.assertRaises(ValueError):
                flight_layout(*args)
        with self.assertRaises(ValueError):
            flight("0010", extra=-1)


if __name__ == "__main__":
    unittest.main()
