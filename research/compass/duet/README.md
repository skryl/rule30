# A header selects the order of three Rule 30 writes

Start two ordinary Rule 30 orbits with the **same numerical rank,
upper program, counter X and two low bits A,B**. At a common date T
the two moving rows agree everywhere from −18 to the right, except
at site 3. At tick T+14,336 the single physical site T+14,318 makes
opposite decisions. This selects different write orders.

| Payload | First three operations | Next three |
| --- | --- | --- |
| 1000110 | Clear A, increment X, clear B | Increment X, set A, set B |
| 0110110 | Increment X, clear B, clear A | Increment X, set A, set B |

After three commands the ranks and elapsed times agree. After six,
the comparison starts again at X+2. This repeats forever. Each
mode visits ranks the other can never visit. The two complete
moving-frame orbits are disjoint even at arbitrary time offsets.

The setting is a persistent bit. The operations have the same net
effect after three commands. A general instruction interpreter and
a stationary halting detector remain open.

## Physical comparison

The low records are the first two reflected Gray bits. The upper
count uses the [Radix](../radix/README.md) blocks beginning at width
three, with arbitrary higher maxima. A disabled block supplies the
initial alignment when X is odd. Every X is admissible.

The payloads have period unit P = 2,048. The same observer recovers
the current header from the row and scans the same moving head. At
address zero it uses a single uncalibrated reading after 7P ticks
on tap 2, which is −18 for both payloads. The higher stages use the
ordinary Radix observer. A one continues the search.

* With the first payload the reading is A XOR B.
* With the second it is B.

This holds for all four operand pairs whenever the scan starts at
zero. At the repeated comparison both operands are one. Let h be
the upper rank. Both programs start the comparison at rank 8h+2
with h even. The entire right suffix from −18, packed low site
first, is 0x66b0014 or 0x64b0014. These numbers differ at bit 21,
which is site 3. This agreement concerns only the suffix. The full
initial patches can differ at many sites farther left.

## Ordinary runs and separate interventions

For X = 0 at the first comparison, both ranks are 2.

| Command | First rank after return | First tick | Second rank after return | Second tick |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 3 | 67,584 | 13 | 1,726,464 |
| 2 | 12 | 1,658,880 | 14 | 1,859,584 |
| 3 | 15 | 1,927,168 | 15 | 1,927,168 |
| 4 | 16 | 2,977,792 | 16 | 2,977,792 |
| 5 | 17 | 3,045,376 | 17 | 3,045,376 |
| 6 | 18 | 3,178,496 | 18 | 3,178,496 |

The first mode's ranks after the first two commands have residues
3 and 4 modulo 8. The second mode instead gives 5 and 6. Each
pair of residues is absent from the opposite mode for all high
counts and programs.

Two one-cell comparisons test the causal dependence.

1. Change site 3 of a comparison row. The scan retains its address.
   The raw decision reverses, and the observer gives the other
   mode's event result through tick 135,168.
2. Start at the preceding write of B. The result one appears at
   tick 118,784 on site 118,766. Change only that output after the
   measurement. The header is preserved. The comparison starts
   14,336 ticks later and its raw reading on the same ray reverses.
   The short-return decision reverses in both modes.

These comparisons make no subsequent register claim about the
edited rows. The two main runs are unedited. Each uses one effective
finite patch with zero periods and only Rule 30 afterward.

## A second input format

A binary first digit gives a simpler comparison starting at rank
8h+6. The first mode increments X, keeping the complemented low
Gray bit Y zero. The second sets Y, increments X, then clears Y.
The two programs rejoin after one command versus three, then each
increments X once more. Here the shorter sequence groups intervals
of the longer one. The ternary example above removes this
subsequence relation.

## Reproduction

```sh
make orbit_fast
python3 -m research compass_duet --triad
python3 -m research compass_duet --triad --compare
python3 -m research compass_duet --feedback
python3 -m research compass_duet
python3 -m unittest tests.python.compass.test_compass_duet
lake build Rule30.CompassDuetTriad
```

The Python observer receives no initial rank or mode. Arithmetic
checks follow the physical measurements, which are replayed as one
orbit per run. The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.Duet`.

| Proof area | Main results |
| --- | --- |
| [Signal](../../../Rule30/CompassDuetSignal.lean), [Header](../../../Rule30/CompassDuetHeader.lean), [Apart](../../../Rule30/CompassDuetApart.lean) | `Panel.function`, `line`, `mode`, `disjoint` |
| [Encoding](../../../Rule30/CompassDuetEncoding.lean), [Input](../../../Rule30/CompassDuetInput.lean), [Edit](../../../Rule30/CompassDuetEdit.lean) | `loop`, `install`, `switched` for the binary digit |
| [Order](../../../Rule30/CompassDuetOrder.lean), [Race](../../../Rule30/CompassDuetRace.lean), [Display](../../../Rule30/CompassDuetDisplay.lean) | `Panel.certified`, `raceReturns`, `table` |
| [Different](../../../Rule30/CompassDuetDifferent.lean), [Relay](../../../Rule30/CompassDuetRelay.lean) | `incomparable`, `common`, `oneBit3`, `relay` |
| [Feedback](../../../Rule30/CompassDuetFeedback.lean), [Triad](../../../Rule30/CompassDuetTriad.lean) | `feedback`, `triad`, `decision`, `preceding` |
