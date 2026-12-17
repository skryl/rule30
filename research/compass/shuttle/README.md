# Returning without comparing a saved row

The [Ring](../ring/README.md) observer can drop the entire saved
survivor band. One external cursor moving at one site per ordinary
tick suffices. The three-entry source, periodic tails, initial patch,
physical lines and all command return times stay the same.

The cursor stores a signed displacement. **It is part of the
observer.** The proof supplies no Rule 30 glider that reverses at
the required times. The observation still needs moving addresses
and an unbounded position. It does not give a stationary alarm.

## The two turns

First pop the input bit. A zero or an empty selected appendant
requires no more work. An empty survivor uses the original fresh
clearances. For a nonempty survivor and a nonempty appendant v,
place the cursor at the current origin and do the following.

1. Move right through a sequence of physical pops. Stop the
   search when site 2 displays empty. Call the last address k.
   The search needs no survivor bit other than the empty test.
2. Reverse left. Take H(v) first clearances at tap 4k. The three
   physical program lines select this constant at the start.
3. Reverse right. End the command at the cursor's first return
   to its origin after this second turn.

With Ring's numerical tape code B, the constant is

```
H(v) = (B(0 :: v) − 202) / 2.
```

For either possible last bit b, B(b :: v) − B([b]) equals twice
H(v). This follows because the term depending on b cancels.
The quantity H(v) exceeds six for every nonempty v.

Take S = 16^k. The first turn occurs after a strobes with a < 6S.
The next segment takes exactly e = H(v) S strobes. One strobe is
32 ticks. At the second turn the signed position is 32(a−e),
strictly negative. The first return to zero takes a further e−a
strobes. Thus the trajectory uses exactly 2e strobes, the required
increase in the launch index. No previously measured Rule 30 bit
enters the final test.

[Cursor](../../../Rule30/CompassShuttleCursor.lean) checks the motion and
first positive return, including the intervening ordinary ticks.
[Write](../../../Rule30/CompassShuttleWrite.lean) proves the same append
times as Ring. [Trial](../../../Rule30/CompassShuttleTrial.lean) gives a
bounded Boolean observation and proves marked-source equivalence
for every three-entry target. The pilot still reads physical site
119+t at recognized launches at tick t.

## How much history is left?

All prefixes of n bits followed by a common final symbol reach
**the identical moving row** at the end of the search. The requested
output rows are pairwise distinct. If a deterministic completion
procedure gets that moving row and some saved information, its
saved state must distinguish all 2^n prefixes.
[Memory](../../../Rule30/CompassShuttleMemory.lean) proves this as an
injection from the 2^n indices into the possible states.

Clock readings, cursor positions and previous addresses count as
saved information here. The cursor changes how the information
is carried. Its range is unbounded. The lower bound applies to
procedures that finish this same scan and then use the moving
row. It does not address other layouts or absolute positions.

## Replay

```sh
lake build Rule30.CompassShuttleMemory
python3 -m unittest discover -s tests -p 'test_compass_shuttle.py'
python3 -m research compass_shuttle --word 10
python3 -m research compass_shuttle --word 11 --steps 1
python3 -m research compass_shuttle --rules '10,01,' --word 001 --steps 4 --clip
```

The first two examples append 0 after popping the first one.
For both survivor values the observer uses the same 1,521
clearances. The cursor returns 1,557,504 ticks after the pop.

| Input | Pop | First turn | Second turn | Return |
| --- | ---: | ---: | ---: | ---: |
| 10 | 32 | 2,592 | 781,344 | 1,557,536 |
| 11 | 224 | 1,760 | 780,512 | 1,557,728 |

The examples were also replayed with AVX-512. The moving observer
rejects any attempt to look back and discards older row snapshots.
Its independent verification log records the raw samples. The
first two examples materialize the complete initial patches. The
third checks the relevant suffix with the same periodic continuation.
