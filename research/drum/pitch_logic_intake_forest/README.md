# Three ternary trees carry two independent input bits and their parity

Three simultaneous [ternary return trees](../pitch_logic_intake_tree/README.md)
now share one ordinary Rule 30 orbit. The first tree carries c,
the second a, and the third a XOR c. At depth n each tree has
3ⁿ distinct addressed receivers, all carrying its own root bit.

Initial cells +15 = a and +54 = c are the only two sites that vary.
The program works with any eastern continuation from +2,533. It
uses the same preselected slot schedule for all four assignments.

## A physical example

Each active slot j sends to P + 9j + k for k = 2, 5 and 8. This
construction assumes P ≥ 4 so the first return follows the three
roots at slots 0, 2 and 4. At P = 4 the first generation is

| Root slot | Root value | Receiving slots | Receiving phases |
|---:|---|---|---|
| 0 | c | 6, 9, 12 | a, a XOR c, a |
| 2 | a | 24, 27, 30 | a XOR c, c, a XOR c |
| 4 | a XOR c | 42, 45, 48 | c, a, c |

These nine receivers give the following readings on four backgrounds
that differ only at the two initial input sites.

| a | c | Front bits by tree |
|---:|---:|---|
| 0 | 0 | 000 000 000 |
| 0 | 1 | 111 000 111 |
| 1 | 0 | 000 111 111 |
| 1 | 1 | 111 111 000 |

For any depth the slots are ordered first by root, then by the
sequence of chosen child digits. The final receiver at depth two
is slot 444, tick 939,761 and site −433,729.

## The ordinary receive law

Use the [relay coordinates](../pitch_logic_intake_relay/README.md). The
front X(j) and phase Q(j) occur at tick 4,697 + 2,106j, at sites
−2,161 − 972j and −2,158 − 972j. The data lamp D(j,k) occurs at
tick 4,783 + 2,106j + 234k and site −2,197 − 972j − 108k.

    X(i) = 1 iff (i = 0 and c = 1)
                 or (i = 2 and a = 1)
                 or (i = 4 and a XOR c = 1)
                 or there exist j,k with D(j,k) = 1 and i = P + 9j + k
    Q(0) = a
    Q(i+1) = Q(i) XOR X(i)
    D(i,k) = X(i) AND (k is 2, 5 or 8)

All nine report samples and all 53 interior pins are low in
every slot. The equation holds without changing the evolving row.

## Why siblings use the right bit

At a receipt the two-bit register can perform either action below.
Both use the same three data lamps and the same visible phase update.

    Hold      (b,q) ↦ (b, q XOR b)
    Rotate    (b,q) ↦ (q, q XOR b)

The roots each rotate. Three rotations restore the original pair.
Every group of three children performs hold, hold, then its parent's
action. The two holds cancel. Consequently each sibling group begins
in its parent's exact register state and finishes in the same state
as its parent finished in.

The two actions differ only in the last quiet delivery before the
next receipt. Holding uses the single-path command sequence.
Rotating uses the two changed operations in the interleaved relay.
The live slot sees the same triple card in either case.

## Testing a physical source

Replace only one of the three outlet lamps of source j by v and
continue ordinary Rule 30. Take q = Q(j). At the addressed child
the front and all three data lamps are v. The rear is q for the
first and last child, and q XOR v for the middle child. This holds
at every eligible source, including originally dark ones.

The test follows one changed register state. Editing a lamp can
also change other future branches. The three trees share two bits
of storage. They do not provide independent memory at every node.

The infinite schedule reserves the addressed slots in advance.
For any finite horizon one can use an ultimately periodic western
supply that works through that horizon. An unbounded queue with
independently writable records and a stationary detector remain open.

## Proof and replay

- [Forest](../../../Rule30/DrumPitchLogicIntakeForest.lean) proves the
  cancellation, the three sibling values and distinct addresses.
- [ForestDates](../../../Rule30/DrumPitchLogicIntakeForestDates.lean) and
  [ForestSchedule](../../../Rule30/DrumPitchLogicIntakeForestSchedule.lean)
  verify the ordering and physical hold or rotate selection.
- [ForestOrbit](../../../Rule30/DrumPitchLogicIntakeForestOrbit.lean) and
  [ForestWire](../../../Rule30/DrumPitchLogicIntakeForestWire.lean)
  give the actual input, phase, emission and single-cell control.
- [ForestLiteral](../../../Rule30/DrumPitchLogicIntakeForestLiteral.lean)
  provides Forest.literal, Forest.finite and Forest.layer.

```sh
make orbit_fast preload_fast
python -m research drum_pitch_logic_intake_forest
python -m research drum_pitch_logic_intake_forest --input 10 --write 2 5 0
python -m research drum_pitch_logic_intake_forest --input 01 --depth 2
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_forest.py -v
```

The depth argument counts complete generations after the three
roots. The optional write is a source slot, outlet index and new
bit, applied after reading the source. Depth two already requires
nearly one million ticks. The replay checks every command, packet,
pin, phase and sampled lamp for the requested interval.
