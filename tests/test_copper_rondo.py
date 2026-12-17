from itertools import product
from unittest import TestCase

from research.copper.rondo.copper_rondo import listen
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.track.clock.track_clock import schedule


class TestRondo(TestCase):
    def test_unknown_start(self):
        n = 350
        hits = set()
        for payload in ("111", "010", "001", "1010010010"):
            p = latch(payload).program
            for width in range(1, 6):
                for word in map("".join, product("01", repeat=width)):
                    ticks = list(schedule(p, word, n))
                    states = list(p.states(encode(word), n))
                    marked = [i for i, z in enumerate(ticks) if z.head == "1"]
                    for launch, first in ((False, 0), (True, 3)):
                        kept = marked[first:]
                        src = [ticks[i].launch if launch else ticks[i].read for i in kept]
                        dates = (t-src[0]+238 for t in src)
                        got = list(listen(dates, launch=launch))
                        want = [i for i, j in enumerate(kept[:-2])
                                if states[j] == (4 if launch else 0, "10000000")]
                        self.assertEqual(got, want)
                        for i in got:
                            hits.add((kept[i+1]-kept[i], kept[i+2]-kept[i+1]))
        self.assertEqual(hits, {(10, 10), (14, 6)})

    def test_invalid_dates(self):
        with self.assertRaises(ValueError):
            list(listen([0, 90, 88]))

    def test_consecutive_only(self):
        self.assertEqual(list(listen([0, 4, 7])), [0])
        self.assertEqual(list(listen([0, 4, 9, 12])), [])
        self.assertEqual(list(listen([0, 3, 35], launch=True)), [0])
