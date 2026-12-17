# Tap listens to the untouched east

Tap turns a low at site 2 on a return date into a short local alarm at
site 0. The alarm checks **three highs two ticks apart** anywhere in the
trace. No phase counter, intervention, or post-start input is required.

Start the western half-line with the
[Standby clock](../steer_standby/README.md). Set sites 0 and 1 to
`10`. Sites 2 and above are completely free. Every claim below concerns
ordinary Rule 30 evolution from that single row.

## What the head does

Let visit number `n` start at tick `18n`. As long as site 2 is high at
each visit, the clock and sites 0 and 1 return intact. Site 0 repeats

```text
100000000010100010
```

No triple occurs, including across frame boundaries. A low at site 2
makes site 1 high a tick later and site 0 high two ticks later. On a
first low at visit `n>0`, that last high completes a triple with the
highs at `18n−2` and `18n`. A low at startup instead gives highs at
ticks 0, 2 and 4.

The two directions are proved together in
[`Head.alarm`](../../../Rule30/QuickLibrarySteerStandbyTapAlarm.lean).
[`Head.first`](../../../Rule30/QuickLibrarySteerStandbyTapAlarm.lean) gives the
first triple's start date exactly. The
[one-frame certificate](../../../Rule30/QuickLibrarySteerStandbyTapFrame.lean)
checks short prefix transitions with all unspecified eastern cells free.
At the last step only two bits are restored. This leaves site 2 available
as the next input.

One can compute that next input directly. With low bit at the left,
let `u` pack sites 3 through 20 at a quiet visit. Initialize

```python
z = 0x31b12 | ((5 | (u << 3)) << 18)
for _ in range(18):
    z ^= (z >> 1) | (z >> 2)
next_input = (z >> 2) & 1
```

These are the 18 local Rule 30 steps with the origin advancing one
cell east per step. No site farther east can affect this visit's result.

## A paired experiment and its limitation

Use two initial rows with the **same arbitrary tail** at every site
from 10 eastward. Pack the ten cells starting at site 0 as `0x3ad`
for the first row and `0x3bd` for the second. They differ only at site 4.
Both start with a high at site 2. The first stays quiet forever. The
second reads a low at tick 18 and completes the first triple at tick 20.
[Lean verifies both outcomes for every tail](../../../Rule30/QuickLibrarySteerStandbyTapSeed.lean).

Thus perpetual silence does not force spatial periodicity in the east.
This particular quiet example is sealed, since no change beyond the
first ten sites can cause a later signal. Longer waits exist in raw runs.
The default replay packs `0x38e6e45` at sites 0 through 25 with zero
tail and gives a first low at tick 198, with triple starting at tick 196.
That example is a finite test. The [listening bound](../steer_standby_tap_bound/README.md)
rules out unbounded delays on this particular clock.

```sh
python -m research quick_library_steer_standby_tap
python -m unittest discover -s tests -p test_quick_library_steer_standby_tap.py
lake build Rule30.QuickLibrarySteerStandbyTapSeed
```

The replay accepts a bit string beginning at site 2 in increasing site
order. It returns the backend, the first low visit number and the first
triple's start tick. A missing event in a finite replay means only that
it was absent in the sampled interval.
