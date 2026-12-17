from itertools import product
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.flights.track_chime_flights import compile_runner, fly, install, pack
from research.track_chime.online.track_chime_online import observe, replay


def expected(rules, word, bound, limit):
    """Independent clock check, using the tag tape unavailable to observe."""
    events = []
    initial = 1 + pack(word)
    for i in range(limit):
        q = 8**i
        n = q*(1+pack(word))-initial
        c = n+2*q
        if not word:
            if c >= bound:
                break
            events.append((n, c, "E", None, None))
            return events, "empty"
        app = rules[i % len(rules)] if word[0] == "1" else ""
        y = n+pack(app)*q*8**len(word)
        m = y+(4 if word[0] == "1" else 2)*q
        if m >= bound:
            break
        events.append((n, c, word[0], y, m))
        word = word[1:]+app
    return events, "command limit" if len(events) == limit else "launch limit"


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class OnlineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.exe = Path(tmp.name)/"flights"
        compile_runner(cls.exe)

    def test_four_programs(self):
        _, rows = replay(self.exe)
        self.assertEqual([why for _, why in rows],
                         ["empty", "launch limit", "empty", "empty"])
        self.assertEqual(["".join(a.head for a in events) for events, _ in rows],
                         ["10E", "11111", "110E", "011E"])
        self.assertEqual([v.launch for v in rows[0][0]], [0, 44, 60])
        self.assertEqual([v.third for v in rows[0][0]], [2, 60, 188])
        self.assertEqual([v.reply for v in rows[1][0]], [28, 252, 2044, 16380, 131068])
        self.assertEqual([v.selected for v in rows[2][0]], [344, 348, 380, None])
        self.assertEqual([v.third for v in rows[3][0]][-1], 1506)

    def test_stop_at_decision(self):
        _, (data, empty, *_) = fly(self.exe, [install(t) for t in ("1", "", "0", "1")], 256)

        def stop(stream, n):
            yield from stream[:n+1]
            self.fail("observer read beyond decision")

        self.assertEqual(observe(("0",), stop(empty, 2))[1], "empty")
        self.assertEqual(observe(("0",), stop(data, 44), 1)[1], "command limit")
        self.assertEqual(observe(("0",), stop(data, 60), 2)[1], "command limit")
        self.assertEqual(observe(("0",), stop(data, 188))[1], "empty")
        self.assertEqual(observe(("0",), data[:188])[1], "launch limit")

    def test_short_tapes(self):
        tapes = ["".join(w) for k in range(4) for w in product("01", repeat=k)]
        bound, limit = 4096, 5
        for a in range(0, len(tapes), 4):
            part = tapes[a:a+4]
            rows = [install(t) for t in part+[""]*(4-len(part))]
            _, streams = fly(self.exe, rows, bound)
            for tape, stream in zip(part, streams):
                for rules in product(("", "0", "1", "10", "01"), repeat=2):
                    events, reason = observe(rules, iter(stream), limit)
                    records = [(v.launch, v.third, v.head, v.selected, v.reply)
                               for v in events]
                    self.assertEqual((records, reason), expected(rules, tape, bound, limit),
                                     (rules, tape))
