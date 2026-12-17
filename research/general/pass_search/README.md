# Recognizing silent passes with a shared dictionary

Look for one block dictionary that decodes every silent pass. The search supports a range of widths and exterior constraints.

[Source](pass_search.py) · [Tests](../../../tests/python/general/test_pass_search.py) · [Build guide](../../../guide/build.md)

From the repository root, run

```sh
make pass_fast
python3 -m research pass_search --help
python3 -m unittest discover -s tests -p test_pass_search.py
```
