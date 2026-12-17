import unittest

from research.compass.write.compass_label import TABLE, label, replay


class LabelTest(unittest.TestCase):
    def test_only_designated_read(self):
        self.assertEqual((label('I').left, label('I').width), (-2338, 2635))
        for inputs in ('00', '01', '10', '11'):
            self.assertEqual(replay(TABLE[7], inputs+'SI', 'I'),
                             [] if inputs == '11' else [6221])

    def test_long_label(self):
        self.assertEqual(replay(3, '11101', '10'), [3587])
        self.assertEqual(replay(3, '11101', '01'), [6221])
        self.assertEqual(replay(3, '11101', ''), [953, 3587, 6221, 11489])


if __name__ == '__main__':
    unittest.main()
