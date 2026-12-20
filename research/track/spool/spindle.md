# Spindle · literal tag records in Rule 30

At the start of a pass the source is a cyclic tag system. Each step pops one
bit, copies the current appendant to the tail if that bit was high, and
advances the rule number modulo eight. Here an **epoch** means as many
steps as the tape length at the start of the epoch. At that boundary the
whole old tape has been processed.

The family in [Track](../../../Rule30/TrackSignalLegal.lean) has these appendants.
Write `Y(b)` for the eight-bit word in the middle column of the second
table. The fixed universal source uses one particular, extremely long
binary payload `P`.

| Phase | Appendant |
| --- | --- |
| 0 | `001000000000` |
| 1 | `000100000000` |
| 2 | `10000000` |
| 3 | `01000000` |
| 4 | `001000000000` |
| 5 | `Y(P[0]) Y(P[1]) … Y(P[last]) 0000` |
| 6, 7 | Empty |

| Letter | Y byte | X byte |
| --- | --- | --- |
| 0 | `00100000` | `10000000` |
| 1 | `00010000` | `01000000` |

## A reusable letter

An X byte at phase zero writes its Y byte and four zero bits. On a
subsequent phase-zero pass, the high bit inside the Y byte now invokes
phase 2 or 3. This returns the original X byte. These are literal cells
in the ordinary Rule 30 history, read east to west. Each byte is at a
new position and the read times follow a fixed schedule.

| Tick | Westernmost physical site | Width | Packet |
| --- | --- | --- | --- |
| `14k` | `j − 10k` | 8 | X |
| `14k + 7` | `j − 10k − 7` | 12 | Y and four zeros |
| `14k + 14` | `j − 10k − 10` | 8 | X again |

Each cycle moves ten sites west. The western stock begins with the
24-bit integer `0x563801` packed with its low bit to the west. In
coordinates moving one site east per tick, the local update is
`x[i] XOR (x[i+1] OR x[i+2])`. The westernmost site's old value is
therefore recoverable from its required future value and sites farther
east. The data has four fixed zero bits on its west edge. These
suffice to prepare the next stock independently of the letter.

[SpindleCycle](../../../Rule30/TrackSpoolSpindleCycle.lean) constructs
the entire infinite western extension. A 28-bit recurrence proves
eventual periodicity with preperiod plus period at most `2^28 + 24`.
[SpindleRun](../../../Rule30/TrackSpoolSpindleRun.lean) proves
`Live.actions` for every cycle. The eastern tail is arbitrary.

There is a physical dependence between consecutive records. At tick
one a generated cell at `j + 5` carries the letter. Setting just this
site selects the new Y and all later returns. At tick seven setting
the literal Y site `j + 1` controls the next X and all later returns.
[SpindleCause](../../../Rule30/TrackSpoolSpindleCause.lean) verifies
these separate interventions. The ordinary runs require no edits.

## Many letters through the first phase change

Each Y record with its trailer is 12 sites long, shifting phase by
four. Starting a Y epoch at phase zero, even ordinals invoke rule 2
or 3. Odd ordinals invoke 6 or 7, so they disappear. Each pair of
epochs therefore keeps every other letter. At an odd number of
letters the next pair starts at phase four.

For nonempty input `w`, set `n = 1 + ν₂(|w|)`, where `ν₂` counts
the factors of two. One finite bank has one lane per input letter and
one extra zero pilot. The stock of each lane depends on its ordinal
and the input length. It has no access to the input bits. Each lane
starts at site `(24n + 8)i` and ends with one X byte. At turn `k`
the mode follows the ordinal `i`.

| Mode | When | Stock | Effect |
| --- | --- | --- | --- |
| Vacant | `2^k` does not divide `i` | `0x14d353` | Stay vacant |
| Drop | `i / 2^k` is odd | `0x563bc0` | Emit Y, then vacancy |
| Keep | `i / 2^k` is even | `0x563801` | Emit Y, then X |

The same recurrence prepares these finite instructions in reverse
order. The pilot's status reports the phase. The reader visits
fixed sites, takes the bytes with live tags, and concatenates them
in lane order. [PassFixed](../../../Rule30/TrackSpoolSpindlePassFixed.lean)
proves the exact tape and phase at all `2n + 1` epoch boundaries,
counting the input. [PassCause](../../../Rule30/TrackSpoolSpindlePassCause.lean)
verifies edits while an input lane is live.

The reusable one-letter circuit can run forever in its periodic stock.
The many-letter proof reaches the first high phase and uses a finite
bank. [Burst](spindle_burst.md) continues through the variable-length
branch and its subsequent read.

## Replay

Build `orbit_fast` first. These commands use the fastest supported
backend and print the sampled words.

```sh
python -m research.track.spool.spindle 10110001
python -m research.track.spool.spindle 10110001 --edit 4 1 Y
python -m research.track.spool.spindle 0 --transport 256 --edit 0 17 X
python -m unittest tests.python.track.test_track_spool_spindle
```

The transport command materializes only the finite prefix of stock
needed for the specified number of cycles. The [tests](../../../tests/python/track/test_track_spool_spindle.py)
verify input locality, independent source pops, single-site edits and
256 physical reuses.
