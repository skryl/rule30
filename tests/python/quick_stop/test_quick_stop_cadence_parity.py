import unittest

from research.quick_stop.cadence_parity.quick_stop_cadence_parity import (
    COLUMNS, INPUT, SITES, SUPPORT, WAIT, decode, observe, replay, seed,
)


class ParityTests(unittest.TestCase):
    def test_layout(self):
        self.assertEqual(INPUT, (29, 27))
        self.assertEqual(COLUMNS, (3, 27, 29, 30))
        self.assertEqual(seed("00"), SUPPORT)
        for w in ("00", "01", "10", "11"):
            for i, x in enumerate(INPUT):
                v = w[:i]+str(1-int(w[i]))+w[i+1:]
                self.assertEqual(seed(w) ^ seed(v), 1 << (x-1))
                self.assertEqual(seed(w) >> (x-1) & 1, int(w[i]))
        with self.assertRaises(ValueError):
            seed("100")

    def test_local_contact(self):
        for w in ("00", "01", "10", "11"):
            trace = replay(w, turns=90)
            self.assertEqual(trace.events, replay(w, "python", turns=90).events)
            self.assertEqual(trace.alarm, {"00": 43, "11": 153}.get(w))
            _, pins = observe(w, trace.events[-1].tick+4)
            t = 2
            for event in trace.events:
                self.assertEqual(t, event.tick)
                local = decode(pins[t:t+5], 0)
                self.assertEqual(local.tape, event.tape)
                self.assertEqual(local.phase, event.phase)
                self.assertEqual(event.head, pins[t].read(SITES[event.phase]))
                t += WAIT[event.phase]
            if trace.alarm is None:
                self.assertEqual([e.tape for e in trace.events[5:11]], ["01", "1", "001"]*2)
            else:
                self.assertEqual(trace.events[-1].tape, "")
                self.assertEqual(trace.events[-1].tick, 23 if w == "00" else 134)

    def test_generated_head(self):
        a = replay("11")
        b = replay("11", edit=True)
        self.assertEqual(b.events, replay("11", "python", edit=True).events)
        self.assertEqual(a.events[:4], b.events[:4])
        self.assertEqual([e.append for e in a.events[:2]], ["001", "01"])
        self.assertEqual([e.tick for e in a.events[:6]], [2, 17, 23, 35, 50, 56])
        self.assertEqual([e.tape for e in a.events[2:6]], ["00101", "0101", "101", "0101"])
        self.assertEqual([e.tape for e in b.events[4:7]], ["001", "01", "1"])
        self.assertEqual((a.events[4].append, b.events[4].append), ("01", ""))
        self.assertEqual((a.alarm, b.alarm), (153, None))
        _, ordinary = observe("11", 50)
        _, edited = observe("11", 50, edit=True)
        self.assertEqual(ordinary[:50], edited[:50])
        self.assertEqual((ordinary[50].x27, edited[50].x27), (1, 0))
        with self.assertRaises(ValueError):
            replay("01", edit=True)
