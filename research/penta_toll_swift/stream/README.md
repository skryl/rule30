# An autonomous register and repeated higher-slot feedback

Start with one black cell at site 3. Write a finite binary input at
sites 0, −1, −2 and so on. Leave everything else white. Rule 30 now
carries a register of arbitrary width through successive sites. A
generated high can affect arbitrarily many higher slots and also
change later readings at the same pair of sites. Neither the clock
nor the future register values are encoded in the input.

The register moves east. Its first two bits perform binary addition
modulo four. A longer register has unboundedly many distinguishable
states and repeated physical transfers. Ordinary binary addition at
every depth, a programmable second counter and a halting alarm for this
register remain open. The [stationary alarm](../drive/README.md) is a
separate construction.

## Replay

Run these from the repository root. The last command checks the
packed calculation against independently evolved full light cones.

```sh
python3 -m research penta_toll_swift_stream
python3 -m research penta_toll_swift_stream --word 101 --slot 6 --margin 2 --direct
python3 -m research penta_toll_swift_stream --slot 23 --margin 12
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_stream.py' -v
```

The three reports use separate widths on the same input row.
`--width` sets the displayed batches. `--depth` sets how many digit
positions to inspect. `--slot` and `--margin` select one generated
high and the number of higher slots for the sensitivity check. For
the last check, `--direct` takes every intervening tick. Its cost
grows exponentially in the source slot and margin. The default skips
whole periods using the proved return of a finite part of the moving
row. The digit report enumerates all requested assignments, so keep
`--depth` small.

## What moves

At site `j ≥ 0`, slot `k ≥ 0` is the raw cell at tick `j+k`. The
phase bit is the cell at site `j+1` at tick `j`. It alternates.
For a batch of width `n`, use the smallest spacing `D ≥ n` congruent
to one modulo four. Batch `m` is the consecutive sequence of `n`
ticks at site `D m`, starting at tick `D m`. It finishes before the
next batch starts. Only the input length and the chosen width affect
the observation schedule. Every intermediate site evolves normally.

* Every possible assignment of the first `n` raw slots occurs at
  every station as the `n` literal input bits vary. Equal phases and
  equal slots determine identical future batches. Distinct states
  never merge. Each slot changes repeatedly.
* In even batches the first two consecutive cells in time count up
  modulo four, low bit first. The simultaneous pair at the station
  and its western neighbor counts down modulo four, station bit first.
* For each depth `d` a fixed width `len(input) + 2^(d+1)` suffices
  on the same orbit. Digit `i` is the first slot to differ after
  `2^i` pairs of batches. The digit flips over that delay, while
  earlier slots repeat. Every block of `2^d` even batches contains
  each assignment to the first `d` digits exactly once. The offsets
  can depend on the seed. They are for analysis only.

The [two-bit operations](../../../Rule30/PentaTollSwiftWakeStreamPair.lean),
[literal encoding](../../../Rule30/PentaTollSwiftWakeStreamMemory.lean),
[odd spacings](../../../Rule30/PentaTollSwiftWakeStreamOdd.lean),
[batch order](../../../Rule30/PentaTollSwiftWakeStreamBatch.lean) and
[phase and reversibility](../../../Rule30/PentaTollSwiftWakeStreamClock.lean)
give the basic register. The [digit bound](../../../Rule30/PentaTollSwiftWakeStreamDigits.lean)
and [joint states](../../../Rule30/PentaTollSwiftWakeStreamCount.lean)
give its depth on one orbit.

## What a single generated bit changes

For five adjacent cells `a b c d e`, two ticks later the center holds

```text
a XOR ((b = c) AND (d OR e)).
```

Changing only `c` affects this result exactly when the next cell
sent east differs from `c`. For slot `k`, every stretch of
`floor((k+4)/2)` stations contains such a gate. The
[local identity and gap bound](../../../Rule30/PentaTollSwiftWakeStream.lean)
hold on the unedited input row.

The stronger sensitivity test takes one generated high with another
high immediately east and `2h` zeros immediately west. Compare the
original future with a separate trajectory differing only by the
suppression of that one high. No intervention occurs in the original
run. For input `101`, slot 6 and `h = 2`, batch width is 11 and
spacing is 13. The source high occurs in batch 1,260 at site 16,380
and tick 16,386.

| Later reading | Original | Single-bit comparison |
| --- | --- | --- |
| Same site two ticks later | 0 | 1 |
| Western neighbor and site one tick later | 11 | 01 |
| Western neighbor and site two ticks later | 10 | 11 |
| Western neighbor and site three ticks later | 01 | 10 |
| Slot 10 of batch 1,890 | 1 | 0 |
| Slot 8 of batch 5,671 | 1 | 0 |

For **every finite input** there are arbitrarily deep source slots
of arbitrarily large least period with the following properties.

1. Sources with any prescribed finite margin recur in arbitrarily
   late batches. Width `n = k + 2h + 1` suffices.
2. For each `1 ≤ s ≤ h`, some delay from `s` to `2s−1` changes a
   reading at the source or its immediate western neighbor. All
   these differences recur together on the translated pair every
   `2^(n+2)` batches. At the actual leftmost front, the original
   pair has this sensitivity for every positive `s`.
3. For each `1 ≤ u ≤ h`, slot `k+2u` is high versus low in the
   comparison at arbitrarily late batches. The batches can differ
   with `u`. A single source change suffices for all these effects.

The key step is [adjacent-column reconstruction](../../../Rule30/PentaTollSwiftWakeStreamEcho.lean).
The original pulse and its comparison differ one site farther west
on each of the first `h` ticks. Equality of both stationary columns
through a whole interval would force that earlier difference to be
absent. See [regeneration](../../../Rule30/PentaTollSwiftWakeStreamGrid.lean),
[return to higher slots](../../../Rule30/PentaTollSwiftWakeStreamReturn.lean),
[lower bounds on period](../../../Rule30/PentaTollSwiftWakeStreamSlow.lean)
and [the combined source theorems](../../../Rule30/PentaTollSwiftWakeStreamSource.lean).
