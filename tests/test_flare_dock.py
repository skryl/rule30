import unittest

from research.flare.dock.flare_dock import PERIOD, STEP, clocks, encode, inputs, move, observe, replay


class Dock(unittest.TestCase):
    def test_fixed_patch(self):
        for m in (1, 2, 7, 100):
            quiet, active = map(encode, inputs(m))
            self.assertEqual(len(quiet.data), 110)
            self.assertEqual((quiet.data[0], active.data[0]), ("0", "1"))
            self.assertEqual(quiet.data[1:], active.data[1:])
            self.assertEqual((quiet.left, quiet.right), (active.left, active.right))
            self.assertEqual((len(quiet.left), quiet.right), (143, "0"))
            self.assertEqual(quiet.start, active.start)
            self.assertEqual(quiet[quiet.start+109], 1)
            other = encode(inputs(m+1)[0])
            self.assertNotEqual(quiet[other.start+109], other[other.start+109])

    def test_dynamics(self):
        for b in (0, 1):
            for look in (0, 1):
                logs = []

                def sense(site):
                    logs.append(site)
                    return b, look

                result = move(sense, 21)
                self.assertEqual(logs, [21])
                self.assertEqual(result, 21-STEP if b or not look else 21+STEP)

    def test_quiet_reads(self):
        for m in (1, 2, 3, 7, 12):
            word = inputs(m)[0]
            row = encode(word)
            _, entries, alarms = replay(word)
            self.assertEqual(alarms, (None, None))
            self.assertEqual({s.rank for s in entries}, {4*m+1})
            self.assertEqual([s.port for s in entries[-6:]], [row.start, row.start-STEP]*3)
            for j, entry in enumerate(entries):
                self.assertEqual(entry.tape, word[j % 2:])

    def test_incoming(self):
        for m in (1, 2, 3, 7, 12):
            word, marked = inputs(m)
            _, entries, alarms = replay(marked)
            self.assertEqual([s.rank for s in entries], list(range(4*m+1, -1, -1)))
            contact = entries[len(marked)]
            self.assertEqual((contact.port, contact.tape), (21+572*m, word))
            self.assertEqual((entries[-1].port, entries[-1].tape), (21, ""))
            t = PERIOD*(4*m+1)
            self.assertEqual(alarms, (t+39, t+40))
            self.assertIsNone(clocks(encode(marked), t+572,
                                     flip=(len(marked)*PERIOD, contact.port))[0])

    def test_each_returned_cell(self):
        for m in (1, 3, 5):
            word = inputs(m)[1]
            row = encode(word)
            _, history = observe(row, 4*m+2)
            for j in range(len(word), 4*m+2):
                pin = history[j].port
                self.assertEqual(pin, 21+STEP*(4*m+1-j))
                self.assertEqual(clocks(row, PERIOD*(4*m+2),
                                        flip=(PERIOD*j, pin)), (None, None))

    def test_independent_replay(self):
        for word in inputs(2):
            self.assertEqual(replay(word, "python")[1:], replay(word)[1:])

    def test_short_film_is_not_a_negative_result(self):
        with self.assertRaises(KeyError):
            observe(encode(inputs(3)[0]), 3)
