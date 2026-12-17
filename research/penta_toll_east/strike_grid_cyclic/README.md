# Every input to the two-rule cyclic tag receiver

[Cyclic.correct](../../../Rule30/PentaTollEastStrikeGridFifoCyclicSimulation.lean)
proves the repository's `Simulation` goal on every finite word for
the cyclic tag program with appendants `11` and the empty word.
The program begins in phase zero. The Rule 30 listener observes a
single fixed spatial word. It fires iff the source halts, with a
complete schedule of all occurrences.

Each original suffix specifies its own western command stream. For
that suffix [Cyclic.family](../../../Rule30/PentaTollEastStrikeGridFifoCyclicSimulation.lean)
is one encoding shared across both original first bits and every
finite eastern patch. The two choices differ at startup only at
site 7. The empty initial word also has an installation. A single
`CTS.Certificate` would require one encoding across all suffixes.

## What the physical state retains

A high in an even-numbered slot produces two ones. A high in an odd
slot produces nothing. The [source law](../../../Rule30/PentaTollEastStrikeGridFifoCyclicLaw.lean)
tracks the exact tape. At boundary `k ≤ p.length` the tape is

    drop k p ++ replicate (2 * count p k) true

where `count p k` counts highs at even indices before `k`. Each
[original command](../../../Rule30/PentaTollEastStrikeGridFifoCyclic.lean)
carries the literal head at site 7. The bit at site 2 records
whether any pair has been generated. An active command updates the
bit by OR with the head. An inactive one passes it unchanged.

At handoff, let `N = 2 * count p p.length`. An empty tape stays
empty. Otherwise, all remaining symbols are ones. The tape returns
to length `N` every two commands. Between returns its length is
`N+1` for even original length and `N−1` for odd original length.
Neither intermediate length can be zero. The physical packet only
tracks occupancy and alternates between a representative pair and
singleton when occupied. The logical tape may be much longer.

This loss of multiplicity is provable. [Cyclic.generated](../../../Rule30/PentaTollEastStrikeGridFifoCyclicSimulation.lean)
shows that `2*n` initial ones produce exactly `n` pairs by handoff.
[Cyclic.compressed](../../../Rule30/PentaTollEastStrikeGridFifoCyclicSimulation.lean)
shows that, at any equal offset from handoff, equal occupancy implies
identical bits at every site strictly below 8. This includes all
eight packet cells and the entire western half-row. No equality of
the eastern remainders is assumed. The older
[aligned simulation](../strike_grid_append/README.md) retains
the exact queue on its restricted family.

## Timing and listening

Every source step takes `B = 524288` ticks. The fixed detector
`Plate.alarm` fires at precisely

    B * (p.length + d) + 69537     for d ≥ 0

when `count p p.length = 0`, and never otherwise. The alarm is
strictly after the empty boundary even on an initially empty tape.
A listener arriving at or after handoff sees another occurrence
within one slot on a halted input. The 18-sample stationary detector
begins 978 ticks later on the same slots.

With the east blank from site 8 onward,
[Leap.listen](../../../Rule30/PentaTollEastStrikeGridFifoLeap.lean) instead
reads one cell per tick. It reads −8 at `t mod B = 69556` and
`t+8` otherwise. One high suffices. The address uses the absolute
tick and permits unbounded jumps. The proof places no bound on
the number of original symbols.

## Replay

```sh
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_append 01 --cyclic --count 3
python -m research penta_toll_east_strike_grid_append 101 --cyclic --count 4
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_append -v
```

The [replay](../strike_grid_append/penta_toll_east_strike_grid_append.py) evolves the raw
cone and separately advances the full tag tape. It compares the
head and vacancy after each transition. On `01`, the odd-slot high
produces nothing. On `101`, two pairs reach handoff together and
share a single occupied packet. The [tests](../../../tests/python/penta_toll_east/test_penta_toll_east_strike_grid_append.py)
also enumerate all binary input words through length nine.

## Complementary occupancy test

[Positive.criterion](../../../Rule30/PentaTollEastStrikeGridFifoPositive.lean)
gives a second installation whose retained flag starts high and
clears on the first active one. Its plate fires in every post-prefix
slot iff at least one pair was produced. No prefix slot ever fires.
This reports a positive count, so its interpretation differs from
the cyclic tag halt alarm. The two installations use exactly the same
fixed spatial detector.

```sh
python -m research penta_toll_east_strike_grid_append 1 --positive --count 2
python -m research penta_toll_east_strike_grid_append 0 --positive --count 2
```

The raw one-bit controls report and stay quiet respectively on the
first slot after handoff.

## Fixed backgrounds across all suffixes

The [fixed-period variant](../strike_grid_growth/README.md)
now gives one `CTS.Certificate` for every input using a finite
number of final reports. The same installation covers a mixed
seven-bit appendant and unbounded generated tape lengths.
