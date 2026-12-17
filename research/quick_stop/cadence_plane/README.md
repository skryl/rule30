# All sixteen four-bit tapes on one fixed board

**Each input bit changes exactly one initial cell.** Cadence Plane runs
the cyclic tag table `(ε, 01)` on all sixteen four-bit tapes. The
support, both tails, the physical alarm, and the four-column readout
are identical for every input. After initialization only Rule 30 acts.

Watch site 3 for the temporal word `11101`. On four inputs it occurs
exactly once, ending at tick 120. On all twelve others the same column
keeps the eleven-tick rhythm forever. The [Lean proof](../../../Rule30/QuickStopCadencePlaneResult.lean)
includes all future time.

## Loading the row

Use the [Quick Stop western field](../free/README.md) through site 0.
Pack `0x19c3380c4a5a8e` to its east, bit zero at site 1 and zeros
after the high bit. For input `abcd`, put the four literal bits at
these sites.

| Input | Site | Contact tick | Observation |
| --- | ---: | ---: | --- |
| a | 81 | 3 | Site 31 is high and site 84 holds a |
| b | 24 | 30 | Site 30 holds b |
| c | 89 | 47 | Site 31 is high and site 84 holds c |
| d | 32 | 74 | Site 30 holds d |

The two input lines have the same eight-cell spacing. Each bit
position is zero on the blank board. No other site depends on any of
the four bits. [Layout](../../../Rule30/QuickStopCadencePlane.lean) proves the
pointwise formula for every integer site.

The board was selected offline using an AVX512 search and packed
Rule 30 replays. The search tested the required finite contact traces,
alarms and recurrent classes for one fixed table and input length.
Loading a new four-bit tape inserts its bits directly. It does not
evaluate the program or select a support word. The earlier
[Cadence Inputs](../cadence_inputs/README.md) used four supports
indexed by a and c.

## What the four columns do

The first contact is at tick 3. The observer follows this rule at
each nonempty contact.

| Site 3 | Head bit | Write | Wait |
| ---: | --- | --- | ---: |
| 0 | Site 31 AND site 84 | None | 27 ticks |
| 1 | Site 30 | Append 01 if the bit is one | 17 ticks |

The data line at 84 carries only a and c. The cyclic tag table
discards both, regardless of their values. On later even contacts
site 31 is always low, giving a zero head regardless of site 84.
The AND is part of the external readout. Site 84 has no established
role in controlling the clock. The write decision uses the other
input line. It remains the observed conjunction of sites 3 and 30.

At tick 91 the remaining queue consists exactly of the generated pairs.

| b | d | Queue at tick 91 | Site 3 |
| --- | --- | --- | --- |
| 0 | 0 | Empty | First and only report at 120 |
| 0 | 1 | 01 | In phase forever |
| 1 | 0 | 01 | In phase forever |
| 1 | 1 | 0101 | In phase forever |

The [whole-tape decoder](../../../Rule30/QuickStopCadencePlaneTape.lean) looks
ahead six contacts. At each contact the empty test is site 3 after
29 ticks if low now or 24 ticks if high now. A high then means empty.
A surviving tape at depth six is a recurring pair or two pairs.
Site 3 distinguishes the two phases. A low at site 30 two ticks
later on the low phase, or one tick later on the high phase, indicates
the extra pair. Working backward, undo any append and prepend the
observed head. This uses exactly sites 3, 30, 31 and 84. The physical
alarm observer only uses site 3.

## Does the read at site 30 matter?

On a separate copy of **each of the four halting orbits**, flip
only site 30 at tick 30. The [comparison](../../../Rule30/QuickStopCadencePlaneCausal.lean)
gives the following results.

* Immediately before the edit the tape is `0c0`. The edited tape is
  `1c0`. The two older bits survive.
* The next tape is `c001`. An actual generated pair now follows those
  two bits. At tick 91 the tape is `01`, then `1`, then `01` again
  indefinitely.
* [Site 3](../../../Rule30/QuickStopCadencePlaneEdit.lean) keeps its original
  rhythm forever. No alarm occurs.

These interventions diagnose a causal connection. All sixteen
ordinary runs are autonomous. The result is bounded to four initial
bits and at most two recurring pairs. Input-independent support in
this family leaves open unbounded storage and a universal program.

## Reproduction

```sh
lake build Rule30.QuickStopCadencePlaneCausal
make orbit_fast
python -m research quick_stop_cadence_plane --edits
python -m unittest discover -s tests -p test_quick_stop_cadence_plane.py
```
