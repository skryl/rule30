# Finite Rule 30 dynamics and a queue example

Each tick applies the local rule to the full light cone. For the word 000 the queue empties at tick 12. For 0101 with two appended ones it grows indefinitely.

[Source](rule30.py) · [Tests](../../../tests/python/general/test_rule30.py) · [Build guide](../../../guide/build.md)

From the repository root, run

```sh
python3 -m research rule30 000
python3 -m research rule30 0101 --ones 2 --steps 8
python3 -m unittest discover -s tests -p test_rule30.py
```
