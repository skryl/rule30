import itertools
import os
import unittest

from research.tag_relay_apex.lamp import tag_relay_apex_lamp as lamp


class LampTests(unittest.TestCase):
    def test_dictionary_and_guard(self):
        for i, initial in enumerate(lamp.tag.WORDS):
            w = initial
            for n in range(6):
                w = lamp.tag.step(w, n)
            k = lamp.rotate.turn(0, lamp.tag.WORDS.index(w))
            self.assertNotEqual(k, 5)
            self.assertEqual(k == 11, not w)
            self.assertEqual(lamp.SELECT[k], lamp.LABEL[int(not w)])
            for n in range(6, 9):
                w = lamp.tag.step(w, n)
            self.assertEqual(k == 11, not w, i)

    def test_reset_and_pin(self):
        for s, table in enumerate(lamp.COMMANDS):
            script = "".join(lamp.pin.compile(table))
            for m, i in enumerate(lamp.LABEL):
                if m == 3 and s != 4:
                    continue
                self.assertEqual(lamp.pin.MESSAGES[i] & 1, m & 1)
                for bit in (0, 1):
                    code = lamp.pin.switch.act(script, lamp.pin.ARRIVE[bit][i])
                    self.assertEqual(lamp.pin.LIFT[code], table[m][bit])
                    self.assertEqual(lamp.pin.LIFT[code] == 5,
                                     lamp.step(s, m, bit) == 3)

    def test_any_replacements(self):
        for start in (0, 1):
            for controls in itertools.product((0, 1), repeat=10):
                state = start
                marked = []
                sent = ""
                for n, u in enumerate(controls):
                    sent += str(state & 1)
                    if lamp.LABEL[state] == 5:
                        marked.append(n)
                    state = lamp.step(n % 5, state, u)
                ok = start and controls[0] and controls[5:9] == (0, 1, 1, 0)
                self.assertEqual(sent[:4], str(start)+"000")
                self.assertEqual(sent[5:9], "0110" if start and controls[0] else "0000")
                self.assertEqual(marked, [9] if ok else [])
                self.assertEqual(lamp.retry_result(sent, "".join(map(str, controls))),
                                 (5542390,) if ok else ())

    def test_alarm_dates(self):
        self.assertEqual(lamp.BOOT, 662650)
        self.assertEqual(lamp.schedule(0)+lamp.PROBES[-1], 5689353)
        self.assertEqual(lamp.schedule(0)+lamp.LENGTH-1, 5689358)
        self.assertEqual(lamp.schedule(1)-lamp.schedule(0), 2709795)
        loss = lamp.BOOT+lamp.tick(6)
        self.assertEqual(loss, 4354435)
        self.assertEqual(lamp.schedule(1)-loss, 3897750)

    @unittest.skipUnless(os.environ.get("APEX_LAMP_FULL"), "six tag steps and ten pin visits")
    def test_edited_append(self):
        r = lamp.replay(3, cut=True)
        self.assertEqual(r.words, ("011", "11", "1", "011", "11", "1", ""))
        self.assertEqual(r.delivered, "1000001101")
        self.assertEqual(r.hits, (5542390,))


if __name__ == "__main__":
    unittest.main()
