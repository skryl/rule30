# A bounded-speed detector on the universal Queue orbit

On both eight-phase CM2 compilers, a reader can move by **at most two cells per ordinary Rule 30 tick** and detect a halt at an arbitrary late cutoff. The route depends only on time and the fixed interpreter. The initial row is precisely the original zero-tail encoding. The reader never writes to it.

In [Raw.cm2 and Raw.twinCM](../../../Rule30/TrackFlagGlideRawListen.lean), for every source instance and every cutoff C, a report occurs after C if and only if the instance terminates. A single finite circuit reads 15 adjacent cells at each tick, stores the preceding view and one Boolean, and has no clock input. Only the address calculation uses the tick.

The route remains close to the line x=t. The deviation is logarithmic, while its distance from a stationary site grows linearly. A stationary physical receiver would still need a way to bring the information back. The one-cell, four-state [PairRead](../../track_pair_read/overview/README.md) detector uses a different trajectory with unbounded jumps.

## How the reader gets its control signals

PairRead supplies three possible appointments in a calendar slot. At reset the reader visits the always-high source. At a later trial it visits one ray in photograph B and then the same ray in A. The first high after a reset identifies the result. B cancels the trial, and A reports a halt. This order also cancels a tie.

Let P be the fixed period, L the number of cells in the program data, and G=L+4. At ordinary tick t, use the PairRead epoch of the strobe number ⌊(t+G)/P⌋. For an appointment at tick s, write d=0 for reset and d=i+1 for photograph index i. The coasting position is t+L+2 on a blank ray. Each appointment adds a lag, truncated below at zero,

- Before s the lag is G+d−k−(s−1−t), with k equal to 3 for reset, 2 for B and 0 for A.
- From s onward it is G+d−(t−s).

Subtract the maximum of the current slot's lags from the coasting position. [Coverage](../../../Rule30/TrackFlagGlideRawSpace.lean) and [separation](../../../Rule30/TrackFlagGlideRawSparse.lean) ensure a nearby event is never lost at a slot boundary. At s the address is s−2−d. The motion is stationary on approach and advances two cells per tick on departure.

| Velocity on arrival | Interpretation of a uniquely identified high |
|---|---|
| −2 | Arm the detector |
| −1 | Disarm without reporting |
| +1 | Report if armed, then disarm |
| 0 or +2 | Silent |

All other steps at +1 arrive on the blank ray. [Raw.speed](../../../Rule30/TrackFlagGlideRawMotion.lean) bounds the velocity on every tick. [Raw.range](../../../Rule30/TrackFlagGlideRawLag.lean) proves

\[
-3-\lfloor\log_2(t+G)/2\rfloor\ \leq\ x(t)-t\ \leq\ L+2.
\]

## Inferring motion from two views

The [lens](../../../Rule30/TrackFlagGlideRawLens.lean) reads the previous stencil at offsets −3 through 11 and compares the current cells at offsets 0 through 8 with the results of one Rule 30 update for each displacement from −2 to +2. The true displacement always agrees. Only a unique displacement with a high central bit can send a symbol. At tick zero the initial center is blank.

A unique displacement need only be proved for resets and first highs. [Raw.shallow](../../../Rule30/TrackFlagGlideRawMarked.lean) uses the fixed stripe 01111 in both universal program headers. On the first three rays this stripe is near enough to distinguish every competing alignment. [Raw.deep](../../../Rule30/TrackFlagGlideRawMarked.lean) uses the high and the three immediately preceding blanks in the same photograph. PairRead retiming proves that these eastern cells still agree with the earlier samples at the later slot. An ambiguous high after a decision may be skipped. [Raw.sameReports](../../../Rule30/TrackFlagGlideRawKeep.lean) proves equality of the resulting alarm traces at every strobe. Between strobes the detector stays silent.

An alternative [Glide.generic](../../../Rule30/TrackFlagGlideResult.lean) keeps the period-three strobe clock and applies to *every* cyclic tag table, using a table-dependent eastern marker in place of the header stripe. Its velocity lies between −1 and +2 and its site never exceeds t. [Glide.cm2 and Glide.twinCM](../../../Rule30/TrackFlagGlideHeader.lean) use the short anchor in the universal program headers.

## Cost and checks

[Raw.addressCorrect](../../../Rule30/TrackFlagGlideArithmetic.lean) proves that the arithmetic calculation gives the stated path. The packed PairRead clock uses a fixed number of word operations for either fixed interpreter. Its [bit budget](../../../Rule30/TrackPairReadBudget.lean) applies at t+G. The extra work consists of at most three ramps, with shifts, integer arithmetic, comparisons and maxima. The timestamps remain extremely large. The program-dependent constants and the wide-word cost model are the same as for PairRead.

[track_flag_glide.py](track_flag_glide.py) implements the address, local test and Boolean detector. Run

```sh
python -m unittest discover -s tests -p test_track_flag_glide.py
```

The tests check the addresses around large appointments, all 32,768 old views with each of the five permitted motions, and the clockless control. With `orbit_fast` present they also check the earlier equivalent photographs on a small table with the same five-cell stripe. The universal and all-tick claims are Lean theorems. The native replay uses reduced dates.

## Monotone variants

[Walk](../walk/README.md) now gives a stronger velocity constraint and a three-cell reader. It tests a single blank window and never revisits a ray it has crossed.

For a direct comparison with PairRead's original photographs, [Cruise.cm2 and Cruise.twinCM](../../../Rule30/TrackFlagCruiseListen.lean) retain the exact report times proved above while removing all westward steps. The only possible velocities are 0, 1 and 2. In the last three steps of an approach, the sequences 001, 021 and 201 identify reset, B and A respectively. A disagreement on the current view implies an earlier disagreement in its backward light cone. Hence the [local lens](../../../Rule30/TrackFlagCruiseLens.lean) can recover the preceding two displacements when needed. Nineteen adjacent cells suffice. The clockless register, observations and [arithmetic address](../../../Rule30/TrackFlagCruiseSpace.lean) are implemented in [track_flag_cruise.py](track_flag_cruise.py), with four checks in [test_track_flag_cruise.py](../../../tests/python/track_flag/test_track_flag_cruise.py).
