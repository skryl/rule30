# Synthesizing a code for cyclic tag traces

Search for a shared input encoding, then check it against a bounded set of head traces. Install the Z3 dependency first.

[Source](search.py) · [Tests](../../../tests/python/general/test_search.py) · [Build guide](../../../guide/build.md)

Start a Python virtual environment and run these commands from the repository root.
The tests compare Z3 with exhaustive enumeration and the native search runner.

```sh
python3 -m pip install -r requirements.txt
python3 -m research search --help
make fast
python3 -m unittest discover -s tests -p test_search.py
```
