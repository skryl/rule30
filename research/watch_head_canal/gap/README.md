# A reading window that closes against every continuation

Place the raw input at sites 1, 2, 3, … and choose a number n.
Watch **01 at sites 0 and 1 on every ordinary Rule 30 tick**.

* A one at site j+1 with all earlier input bits zero reports at
  tick j if j < n.
* If the first n input bits are zero, there is never a report.
  This includes n = 0 and every possible continuation starting
  at site n+1. There is no required blank spacer at the boundary.

For example, `0001110` with n = 3 stays silent forever. With n = 4
the detector first reads 01 at tick 3.

```sh
python -m research watch_head_canal_gap 3 0001110
python -m research watch_head_canal_gap 4 0001110
python -m unittest discover -s tests -p test_watch_head_canal_gap.py
lake build Rule30.WatchHeadCanalGapList
```

## The control and the data are independent

The [western strip](../../../Rule30/WatchHeadCanalGapController.lean) occupies
sites 1 − 41(n+37) through 0, with a period-533 exterior. Its bits
depend only on n. Backward preparation prescribes site 0 until the
first report. On silent runs the sequence through tick n+36 is

    n zeros, 30 ones, 0100010.

The [Python encoder](watch_head_canal_gap.py) works with a whole
column of these times as one integer. Each new column farther west
uses the two immediately preceding columns and the final medium bit.
After 41 sites of extra width per step the specified periodic exterior
is restored. The [installation proof](../../../Rule30/WatchHeadCanalGapCode.lean)
uses the fixed blank right exterior for finite data.

While site 0 stays low, the first eastern one advances exactly one
site west per tick through the zeros. Its arrival depends on no
higher bits. [Gap.first](../../../Rule30/WatchHeadCanalGapBlock.lean) gives
both directions and excludes all earlier ticks. Given a list of
request times, [Gap.earliest](../../../Rule30/WatchHeadCanalGapList.lean)
selects the first in the interval without sorting or finding the
minimum during installation.

## Why the lock lasts

1. [Twenty-seven high ticks](../../../Rule30/WatchHeadCanalGapHold.lean)
   force sites 1 through 6 to 010101. A comparison with a pinned
   left half is used only over those 27 ticks.
2. [The transient table](../../../Rule30/WatchHeadCanalGapTable.lean)
   permits all 32 assignments of the next five sites and a fresh
   unconstrained twelfth site every tick. The remaining ten control
   bits force the eleven-site prefix into one of seven states.
3. [Gap.permanent](../../../Rule30/WatchHeadCanalGapSeal.lean) closes the
   proof using the existing [Canal lock](../../../Rule30/WatchHeadCanalSafe.lean).
   The periodic western exterior is active again.

The detector receives no clock or cutoff input after initialization.
The installation encodes a finite deadline. It can qualify an unknown
first arrival within that range. It does not supply a test for a
universal program that might halt at any future time.
