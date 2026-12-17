# One initial bit selects a first break among 67 dates

Watch site **3** on the [autonomous oscillator](../free/README.md).
One finite row keeps it in phase forever. Change just one cell of
that row at initialization and there are at least **67 distinct**
first breaks to choose from. A second board has 63. No pulse list,
time limit or control is supplied to the running system.

| Board | Reference enters the proven waiting set by trial | First report dates, in ticks | Site to change for the last listed date |
| --- | ---: | ---: | ---: |
| 63 | 985 | 32 through 10,350 | 2,367 |
| 67 | 1,022 | 32 through 11,098 | 2,522 |

These dates are discrete. The entry counts give verified choices,
with no claim that the lists are exhaustive. Both reference rows
have the same western installation, the same low twenty positive
sites and a blank eastern tail. Their trajectories eventually
alternate the seven-cell operands 42 and 79. Both are unsuccessful.
The column stays exactly on `10101111100` from tick zero.

On board 67 change site 2,522 only. Sites 21 through 27 then go
through 1,006 unsuccessful trials. At tick 11,066 they read 39,
low bit first. The next stages produce a five-cell hit and the
first extra high at site 3. Tick 11,098 ends the sole occurrence
of `11101`. Every 45 samples from this point onward include an
eleven-tick disagreement.

## How to check it

```sh
make orbit_fast chord_search
python3 -m research quick_stop_chord
python3 -m research quick_stop_chord 66
python3 -m research quick_stop_chord 62 --board 63
python3 -m research quick_stop_chord --search
python3 -m unittest discover -s tests -p test_quick_stop_chord.py
lake build Rule30.QuickStopChordResult
```

[The search](../../../native/chord_search.cpp) starts with the 26-bit positive row.
It scores a row by the number of trials before either a trigger or
entry into a region where even arbitrary fresh bits cannot cause a
trigger. It mutates up to four sites near the estimated edge of
influence, allowing short backtracks after an initial greedy pass.
It then scans single-cell alternatives to each selected reference.
The search uses AVX-512, AVX2 or scalar updates. The replay uses
the separate native light-cone runner and checks every output tick.

[Lean](../../../Rule30/QuickStopChordResult.lean) checks the tables in
[Data](../../../Rule30/QuickStopChordData.lean) by kernel reduction in small
batches. It neither runs nor trusts the search. The chart packs one
24-bit entry per choice. Bits 0 through 11 give the absolute site,
12 through 22 the number of failed trials and 23 the excess delay
over two cycles. Only the site is used in making the row.
[Stable](../../../Rule30/QuickStopChordStable.lean) proves both infinite
negative cases. [Row](../../../Rule30/QuickStopChordRow.lean) proves strict
ordering, the one-bit difference and robustness to arbitrary
continuations past the shared finite observation cone.

This is an autonomous sampling result. The number of demonstrated
dates is finite, and the seven-cell predicate has yet to be tied
to unscheduled halting of a universal source program.
