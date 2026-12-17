# Testing a five-cell alarm

Check every alarm on a five-cell header against the inputs that should remain silent.

[Source](silence.py) · [Tests](../../../tests/python/general/test_silence.py) · [Build guide](../../../guide/build.md)

From the repository root, run

```sh
make silence
python3 -m research silence --help
python3 -m unittest discover -s tests -p test_silence.py
```
