# Holly Tally – three retained bits and an independent pulse

A Rule 30 register can count incoming pulses modulo eight on one orbit.
Each turn takes 69,537 ticks. All eight previous counts are possible
with either incoming bit. Changing that single bit changes the count
by one and leaves the entire remaining control stream intact.

The pulse comes from the western program fixed at initialization.
The register retains three bits between turns. A fourth independent
bit is present at the interaction, but it is consumed. This is a
finite-state transducer. A queue that can grow and later return its
own output to this contact is still missing.

## Physical timing

| Tick within a turn | Site | Observation |
| ---: | --- | --- |
| 0 | 4, 6, 7 | Count in binary, most significant bit complemented |
| 965 | −850 | Start of the vertical word exactly when this count is zero |
| 1,291 | −850 | Low for zero, high otherwise |
| 59,241 | 4,752 | Landing after the usual Holly flight |
| 64,155 | 2,484 | Register enters the contact circuit |
| 64,389 | 2,371 | Incoming pulse |
| 64,389 | 2,380, 2,382, 2,383 | Encoded old count, high bit first |
| 64,480 | 2,334 | Result before the final permutation |
| 69,537 | 4, 6, 7 | Updated count in the original format |

The old counts 0 through 7 have contact codes `0 4 7 1 3 2 6 5`.
The circuit uses 18 spin commands, then 273556 or 289940 depending
on the pulse, then 9863 and five spins. The two possible commands
differ only in bit 14. The important extra check is that the remaining
western data is unaffected. Over the first 13 ticks the two boundary
columns agree in every case. This lets us recover exactly the same
program suffix from either choice at the contact.

After this short circuit, a zero pulse takes the eight ordered counts
to packet codes `0 4 5 1 6 3 2 7`. A one pulse gives the same list
rotated by one position. One common exit permutation therefore
decodes both, implementing addition by the pulse modulo eight.

## What Lean checks

[Core](../../../Rule30/HiddenTileHollyTallyCore.lean) checks all packet paths
and the protected boundary. [Pin](../../../Rule30/HiddenTileHollyTallyPin.lean)
proves that either value works with all other cells left untouched.
[Turn](../../../Rule30/HiddenTileHollyTallyTurn.lean) and
[Run](../../../Rule30/HiddenTileHollyTallyRun.lean) join these paths on the
same raw orbit. [Period](../../../Rule30/HiddenTileHollyTallyPeriod.lean)
gives shared periodic exteriors for all initial register values for
each fixed eventually periodic input stream.

[Alarm](../../../Rule30/HiddenTileHollyTallyAlarm.lean) and
[Clock](../../../Rule30/HiddenTileHollyTallyClock.lean) reuse both fixed
Holly detectors. For a common pulse stream the two traces at −850
can differ only at tick 1,291 of each turn, exactly when one register
is zero and the other is nonzero.
[Count](../../../Rule30/HiddenTileHollyTallyCount.lean) proves the following.

* `four`, `distinctCodes` and `independent` give all sixteen contact
  cases, with identical data west of the contact except for the pulse
  when the suffix is held fixed.
* `Ready.sum` gives the initial count plus the number of previous
  pulses modulo eight. `Ready.report` characterizes the spatial and
  vertical detector at every tick, including between expected dates.
* `Ready.edit` follows a one-cell diagnostic change for every subsequent
  turn. With all ones, `Ready.dates` and `Ready.lost` show that losing
  one pulse delays the phase of all later zero reports by one turn
  modulo eight.

## Replay

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_tally 110 110 --scan
python -m research hidden_tile_holly_tally 110 110 --flip 1 --scan
python -m unittest discover -s tests -p test_hidden_tile_holly_tally.py
```

The first run counts 6 → 7 → 0 → 0 with a vertical alarm starting at
tick 140,039 during the three sampled turns. The second forces the
second pulse low after sampling it. The counts become 6 → 7 → 7 → 7,
and no alarm appears. The edit is a causal test only. The first run
uses ordinary Rule 30 throughout.
