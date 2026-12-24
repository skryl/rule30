# A finite age certificate at the west edge

[SyncWest.exact_age](../../../Rule30/BobbinLogicTailPrimeEpochSwitchAnchor.lean)
distinguishes a chosen Rule 30 age $T$ from **every other age** of
the same reference row. Install the row at any age $A$ by translating
its right-moving frame by $20\lfloor 2A/20\rfloor$ sites. When $A$
is a multiple of twelve, the period-20 east background keeps its phase.
The west edge lies between sites −60 and −41.

At tick $t$, a passive comparison of the sites from $-60-t$ to
$22T-t$ succeeds exactly when $A+t=T$. It compares against a fixed
list of twenty words of length $61+22T$. The list covers the twenty
possible edge positions. The comparison needs neither the age $A$
nor the edge position as an input. No site is modified.

## Why the signal is exact

* In the west-moving frame, a reference patch beginning with 10 at
  sites −41 and −40 changes to 11 on its first tick. That pair remains
  11 forever.
* In the east-moving frame an output bit $d$ and predecessor bits
  $b,c$ to its right recover the predecessor at the current site as
  $d\oplus(b\lor c)$.
  [SyncWest.synchronizes](../../../Rule30/BobbinLogicTailPrimeEpochSwitchWind.lean)
  checks all four possible pairs for all twelve phases of the wind.
  One twenty-cell output period forces the same recovered pair in
  each case. The earlier bits to the west are then forced.
* [SyncWest.rollback](../../../Rule30/BobbinLogicTailPrimeEpochSwitchWind.lean)
  traces agreement backward by one tick using twenty sites for the
  wind and two for the difference in frame speeds.
  [Fresh.unique](../../../Rule30/BobbinLogicTailPrimeEpochSwitchAge.lean)
  iterates until one compared history reaches its first row. If the
  ages differed, the other history would have 11 at its west edge,
  contradicting the match.

The [tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_anchor.py)
check all 48 inverse cases and compare ages 0 through 96 against 113
ticks of each of nine installed rows. They use the payload-19 row
and the native light-cone implementation when available.

~~~sh
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_anchor
lake build Rule30.BobbinLogicTailPrimeEpochSwitchAnchor
~~~

A certificate is specific to a fixed reference and target age.
Recognizing a finite list of known dates does not detect an event
whose first occurrence may be arbitrarily late.
