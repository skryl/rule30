# Four generations of literal eight-rule records

The input is a word of **any odd length**. Each letter occupies a
170-cell block of a finite Rule 30 row between two blank exteriors.
The block changes in exactly two places when its letter changes. No
program, timing or cell writes are supplied after initialization.

At ticks 17, 30, 59 and 77, regularly spaced slots hold the complete
next four generations of a cyclic tag system. Every source bit has its
own physical cell. The third and fourth generations have data-dependent
lengths. Their unused positions are padded with physical zeros. Each
stage works in parallel across the word. A stage consumes one whole
generation, with no claim of a distinct physical tick for each source
pop.

A later gate uses two of the generated records together. In the
[example below](#an-interaction-between-records) sites 932 and 933 at
tick 592 give the two possible high positions in a sixth-generation
record. Changing either of the generated records at tick 77 changes
the later calculation exactly as predicted. The right operand also
admits three successive single-site interventions as it travels.

**Scope.** These are finite-depth computations on unbounded input
words. The longer gate has a specified local input format, and its
identification with the end of the tape requires an alignment condition.
We do not have a complete fifth or sixth physical generation, an
indefinitely reusable queue, or a fixed halt alarm.

## Replay

From the repository root, run

```sh
python -m research.track.kiln.track_kiln 000000100 --pair 2
python -m research.track.kiln.track_kiln 000000100 --pair 2 --feed 100
python -m research.track.kiln.track_kiln 000000100 --pair 2 --switches 10000
python -m research.track.kiln.track_kiln --check
python -m research.track.kiln.track_kiln_masks
python -m unittest discover -s tests/python/track -p test_track_kiln.py -v
lake build Rule30.TrackKilnGap
```

The [replay](track_kiln.py) samples exact finite cones. It compares
the physical slots with a separate execution of the cyclic tag
system, one literal bit at a time. `--feed` and `--switches` request
separate diagnostic runs. On a tick with a requested change the
Python sampler prints the value **before** that change. The
[tests](../../../tests/python/track/test_track_kiln.py) also exercise the
smaller converter and check the mask construction.

## The source computation

Write `X(0)=10000000`, `X(1)=01000000`, `Y(0)=00100000`,
`Y(1)=00010000` and `Z=0000`. Extend X and Y by concatenation.
Use payload `01` in the [eight-rule compiler](../signal/README.md).
Starting at cursor 0 with X(w), pop the first bit and advance the
cursor modulo eight. Only a high bit appends the indicated word.

| Cursor | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Append | Y(0)Z | Y(1)Z | X(0) | X(1) | Y(0)Z | Y(01)Z | ε | ε |

A generation takes as many pops as the tape length at its start.
Define T(w) to retain letters 0, 2, 4, … and set E(0) = `0`,
E(1) = `01`. For initial length n odd, put v = T(w) and
m = (n+1)/2. The next four tapes follow directly from the cursor.

1. Each X(a) writes Y(a)Z. The next tape has 12n bits.
2. Twelve is four modulo eight. Thus successive Y records take turns
   between cursor 0 and cursor 4. Records at even indices write X(a).
   Records at odd indices hit rules 6 or 7 and append nothing. The
   result is X(v) at cursor 4 because n is odd.
3. Each X(a) now writes Y(E(a))Z. A one adds eight extra raw bits.
   The new length is 12m plus eight times the number of ones in v.
4. Each third-generation record has length four modulo eight,
   regardless of a. This time the starting cursor is 4. Odd indices
   in v write X(E(a)) and the others write nothing. Equivalently,
   take letters 2, 6, 10, … of w, apply E to each, concatenate and
   encode with X.

For the sample input `000000100` the source and physical counts are

| Rule 30 tick | Source pops | Cursor | Raw source length |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 72 |
| 17 | 72 | 0 | 108 |
| 30 | 180 | 4 | 40 |
| 59 | 220 | 4 | 68 |
| 77 | 288 | 0 | 24 |

[TrackKilnProgram](../../../Rule30/TrackKilnProgram.lean) derives the
source passes and counts, including actual invocations of rule five.
[TrackKilnPass.fourPasses](../../../Rule30/TrackKilnPass.lean)
identifies all four tapes with raw slices of one unedited Rule 30 run.

## Physical layout

Within slot i, add 170i to each address below. Count sites and
indices from zero. The four initial masks in [TrackKilnUnit](../../../Rule30/TrackKilnUnit.lean)
are selected by i modulo four. Insert the eight literal X bits at
offset 123, leaving the rest of the mask alone.

| Tick | Positions | Slots used | Contents |
|---:|---|---|---|
| 0 | 123–130 | All | X(a) |
| 17 | 114–125 | All | Y(a)Z |
| 30 | 109–116 | All | X(a) for even i, eight zeros for odd i |
| 59 | 83–102 | Even i | Y(E(a))Z, padded to 20 |
| 77 | 77–92 | Even i | X(E(a)) for i ≡ 2 mod 4, padded to 16. Sixteen zeros for i ≡ 0 mod 4 |

At tick 59, offset 94 is high exactly when the extra Y(1) record
is present. At tick 77, offset 86 plays that role for the extra X(1)
in a retained slot. These occupancy tests explain how to concatenate
the displayed slots for comparison with the source. They never
supply data to the automaton.

The first cone produces a 136-cell result from 170 cells. The next
three cones reduce the certified width to 110, 52 and finally 16.
The last sixteen cells therefore need no assumption about any
neighboring block. A calculation with k independent source letters
really has k separate local writes at tick 17.

[TrackKilnPath](../../../Rule30/TrackKilnPath.lean) and
[TrackKilnRow](../../../Rule30/TrackKilnRow.lean) allow independent
diagnostic switches in every block. Swapping both one-hot bits at
116 and 117 at tick 17 changes the corresponding X value at tick
30 if it survives. Swapping 109 and 110 then changes which expansion
is written. At tick 59 a single toggle at 94 selects the extra record.
Every combination gives the indicated fourth-generation result. The
entire 52-cell cone at tick 59, including both guards, depends on
the updated letter and the slot mask alone.

### Finding the blocks

Use the coordinate j = site − tick. A step in this frame replaces a
cell by itself XOR the OR of the next two cells. Given cells strictly
to the east, a desired value after any fixed delay determines that
cell's initial value. Work backward in space, one column at a time.
This gives a direct way to recover a western prefix, and to reject
it if two input letters would require different controls.

[track_kiln_masks.py](track_kiln_masks.py) reconstructs the four masks from
the 68-cell converter, a 55-cell intermediate strip and two 24-cell
guards. The strip and guards are finite search results. The script
first recovers a prefix in the tick-30 row that gives the desired
guard after 29 further ticks. It then recovers the corresponding
initial prefix. The two data choices give the same fixed controls.
In the discarded slots the earliest 79 cells have no effect on
the first two outputs. Changing those spare controls makes the
later interaction possible. The Lean proofs verify the resulting
masks directly, independently of the search.

## An interaction between records

Use the nine letters `pqa000bcd`, with p, q, a, b, c, d arbitrary.
At tick 77 the two surviving slots contain X(E(a)) and X(E(b)).
Their optional highs are at sites 426 and 1106. From these two
records the source's next two passes keep the even-indexed letters
in E(a)E(b).

| a | b | E(a)E(b) | Kept letters | Tick 592, sites 932 and 933 |
|---:|---:|---|---|---|
| 0 | 0 | 00 | 0 | 00 |
| 0 | 1 | 001 | 01 | 01 |
| 1 | 0 | 010 | 00 | 10 |
| 1 | 1 | 0101 | 00 | 10 |

The two reported bits are `a` and `(!a) AND b`. The first source
record changes the alignment of the second. In particular, b
affects the second answer only when a is low. `00` means the second
retained record is absent. There is no claim that the next six cells
are zero. The full six-pass source takes 320 + 28(a+b) pops in the
subfamily where p, q, c and d are zero.

More generally, the physical calculation works on any seven
consecutive letters `a000bcd` starting at i ≡ 2 mod 4. Both earlier
and later letters can be arbitrary. The two-cell cone is 1,186 sites
wide, contained within the seven slots. Add 170i to each relative
position below. The two-column calculation at tick 592 is local
for every such block. Its **source identification at the end of the
tape** requires these seven letters to be the last seven and the
earlier fourth-generation output to contain an even number of X
letters. For the nine-letter example there are no earlier output
letters. [TrackKilnSix](../../../Rule30/TrackKilnSix.lean) proves both
the general identity and the example.

| Tick | Left relative position | Right relative position | Absolute sites for i = 2 |
|---:|---:|---:|---|
| 77 | 86 | 766 | 426, 1106 |
| 98 | 107 | 758 | 447, 1098 |
| 306 | 315 | 675 | 655, 1015 |
| 501 | 510 | 626 | 850, 966 |
| 592 | 592 | 593 | 932, 933 |

The first four rows read a and b on the ordinary run. The last row
reads their joint answer. The following experiments distinguish a
causal connection from mere agreement of two measurements.

* [TrackKilnCross](../../../Rule30/TrackKilnCross.lean) permits either
  or both generated highs at tick 77 to be changed. The updated
  letters control the answer for **every** original a, b, c and d.
* [TrackKilnTransport](../../../Rule30/TrackKilnTransport.lean) adds
  independent changes at the right-hand sites at ticks 98, 306 and
  501. Every subsequent right contact carries the latest value.
  This covers all 512 cases of the four input bits and five switch
  bits. The five bits of `--switches` request these changes in order.
* [TrackKilnUpstream](../../../Rule30/TrackKilnUpstream.lean) separately
  changes the **right** record at ticks 17, 30 and 59, in any
  combination. The updated bit reaches the 77 and 501 contacts
  and the final gate. These are the three bits of `--feed`.

The earlier changes do **not** work symmetrically.
[TrackKilnGap.gap](../../../Rule30/TrackKilnGap.lean) starts with nine
zero letters and toggles site 434 at tick 59. Sites 417–432 at tick
77 then read X(01), exactly as desired. At tick 592 the pair is
`01`, whereas replacing a by 1 in a fresh source would give `10`.
A correct intermediate record alone cannot certify the later
computation. The cells outside that record matter.

## Smaller converter and delayed reads

For the first two passes only, a different row works on **every**
word, including the empty word, and every payload. Run

```sh
python -m research.track.kiln.track_kiln 0110101100 --short --payload 010101
```

The [68-cell block](../../../Rule30/TrackKilnBlock.lean) has X at 44–51,
Y(a)Z at 35–46 after 17 ticks and X or eight zeros at 30–37 after
30 ticks. [TrackKilnSource](../../../Rule30/TrackKilnSource.lean)
proves the exact tapes after 8n and 20n source pops. The payload
has not yet been used. [TrackKilnEdit](../../../Rule30/TrackKilnEdit.lean)
combines arbitrary changes of the two Y data bits in every slot,
including invalid pairs. Removing the sole high on a retained
slot changes the final bit of the output.

The [return theorem](../../../Rule30/TrackKilnReturn.lean) uses the
right-moving frame on this finite patch. At every additional delay
k × 2^(68n) the whole stored array returns, shifted right by the
delay, with its gates intact. A single replacement at tick 17
also persists at every such return. This is an upper bound on a
period and a replay of the same two passes. It does not advance
the source through further generations.
