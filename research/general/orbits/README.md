# Sampling one finite light cone

Sample many windows during one exact Rule 30 evolution. A single run can serve different positions and times.

Import this library as `research.general.orbits.orbits`.

[Source](orbits.py) · [Tests](../../../tests/python/general/test_orbits.py) · [Build guide](../../../guide/build.md)

From the repository root, run

```sh
make orbit_fast
python3 -m unittest discover -s tests -p test_orbits.py
```

## Sampling near a blank eastern tail

With a zero right background, use `suffix(row, windows)` to sample
the same physical windows as `sample` without sending a cone that
grows in proportion to the final tick.

```python
from research.general.orbits.orbits import suffix
from research.general.rule30.rule30 import Row

row = Row("1011")
backend, data = suffix(row, [(0, 0, 4), (1000000, 999984, 16)])
```

The moving coordinate i means physical site t + i at tick t. Its
next bit is the old bit XOR the OR of the next two bits to the
east. Thus the simulation can omit every initial site west of
the smallest requested coordinate. Every site east of the initial
rightmost high stays zero in this frame. Memory use for the evolving
strip depends only on its width. Runtime still grows with tick count.

The native form is `orbit_fast auto --suffix`. Give a binary strip
on the first line, then one request per line with the tick, the
zero-based position within the moving strip and the positive width.
The right half-line is blank. This mode permits no interventions.
The Python function accepts **physical** addresses and converts them
to positions in this strip.
