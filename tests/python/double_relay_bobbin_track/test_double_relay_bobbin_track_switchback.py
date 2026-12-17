import itertools
import os
import unittest

from research.double_relay_bobbin_track.switchback.double_relay_bobbin_track_switchback import (
    ASK, DUAL, HOLD, LENGTH, POLL, QUIET, REST, RING, SCRIPT, SLOT,
    detect, replay, schedule, seed, table,
)
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import PROBES, pattern


class SwitchbackTests(unittest.TestCase):
    def test_all_nine_bridges(self):
        self.assertEqual(set(SCRIPT), set(itertools.product((ASK, RING, QUIET), repeat=2)))
        for key in SCRIPT:
            self.assertEqual(table(key), (QUIET, RING, *key))
            trace = list(schedule(key, [0, 1, 0, 1, 1, 1, 0]))
            for _, state, b, gate, after in trace:
                self.assertEqual(dict(zip((13, 6, 11, 5), table(key)))[gate], after)
                self.assertEqual(gate == 5, state == RING)
                if state == ASK:
                    self.assertEqual(after == RING, bool(b))

    def test_rearm(self):
        for bits in itertools.product((0, 1), repeat=10):
            for key in (DUAL, REST, POLL, HOLD):
                trace = list(schedule(key, bits))
                contacts = [(t, b) for t, s, b, _, _ in trace if s == ASK]
                hits = [t+2683 for t, s, _, _, _ in trace if s == RING]
                if key == HOLD:
                    self.assertEqual(contacts, [(0, bits[0])])
                    self.assertEqual(hits, [t*SLOT+2683 for t in range(1, 10)] if bits[0] else [])
                    continue
                for (t, b), (next_t, _) in zip(contacts, contacts[1:]):
                    actual = [u for u in hits if t < u < next_t]
                    if key == DUAL:
                        self.assertEqual(actual, [next_t-40733])
                        self.assertEqual(next_t-t, 86832 if b else 130248)
                    else:
                        self.assertEqual(next_t-t, 130248 if key == REST and b else 86832)
                        self.assertEqual(actual, [t+46099] if b else [])

    def test_detector_projection(self):
        target = pattern()[:LENGTH]
        self.assertEqual(len(target), 6744)
        self.assertEqual(len(set(PROBES[:17])), 17)
        for dense in (True, False):
            self.assertEqual(detect(target, dense), (0,))
            self.assertEqual(detect(target[:-1], dense), ())
            for k in PROBES[:17]:
                self.assertEqual(detect(target[:k]+"0"+target[k+1:], dense), ())

    @unittest.skipUnless(os.environ.get("TRACK_SWITCHBACK_FULL"), "long raw cones")
    def test_hot_edit(self):
        base = replay(DUAL, 1, 5)
        edit = replay(DUAL, 1, 5, flip=86832)
        self.assertEqual(base.contacts, ((0, 1), (86832, 1), (173664, 1)))
        self.assertEqual(edit.contacts, ((0, 1), (86832, 0), (217080, 0)))
        self.assertEqual(base.hits, (46099, 132931, 219763))
        self.assertEqual(edit.hits, (46099, 176347))

    @unittest.skipUnless(os.environ.get("TRACK_SWITCHBACK_FULL"), "long raw cones")
    def test_east_selects_second_gap(self):
        x = seed(DUAL, 1, 6)
        y = seed(DUAL, 1, 6, east="00001")
        self.assertEqual(x.start, y.start)
        self.assertEqual(x.data+"00001", y.data)
        self.assertEqual(y[229], 1)
        self.assertEqual(x[229], 0)
        self.assertTrue(x.data.endswith(seed(DUAL, 1, 3).data))
        self.assertEqual(replay(DUAL, 1, 6, east="00001").hits, (46099, 176347, 263179))
        self.assertEqual(replay(DUAL, 0, 6, east="0000000001").hits, (89515, 219763))

    @unittest.skipUnless(os.environ.get("TRACK_SWITCHBACK_FULL"), "long raw cones")
    def test_physical_modes(self):
        self.assertEqual(replay(HOLD, 0, 3, east="1110", right="111000").hits, ())
        self.assertEqual(replay(HOLD, 1, 3, east="0011", right="01").hits, (46099, 89515, 132931))
        self.assertEqual(replay(POLL, 0, 3).hits, (132931,))
        self.assertEqual(replay(REST, 0, 5).contacts, ((0, 0), (86832, 1), (217080, 0)))


if __name__ == "__main__":
    unittest.main()
