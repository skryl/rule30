# Landing — a generated bit from the eight-rule table

After two raw commands on one input letter, eight raw zeros stand in
front of a bit the machine has just appended. The **same rank 31** on
the second visit after initialization sends that bit to the stationary
alarm. This works for every fixed binary parameter P. The constructor
still selects the visit, and the physical dates for the two inputs differ.

## The eight cyclic appendants

X0 and X1 are `10000000` and `01000000`. Y0 and Y1 are `00100000`
and `00010000`. Z is `0000`. Extend X and Y over binary words by
concatenation. The raw input is X(w). Delete the front bit and append
the entry for the current instruction if the deleted bit was one.
Advance the instruction modulo eight on each deletion.

| Instruction | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Appendant | Y0 Z | Y1 Z | X0 | X1 | Y0 Z | Y(P) Z | empty | empty |

The literal header contains 56 + 8|P| appendant bits. The standard
framing uses a strobe every 2^(56 + 8|P|) ticks. For P=1011 that is
2^88 ticks per strobe. There is no claim here about the computational
power of this family.

For X0 the first command appends Y0 Z. For X1 the second appends Y1 Z.
After both deletions the queue is six old zeros followed by Y(b) Z.
At zero-based offset eight it contains the complement of the input.
The calibrated head contact is low on a one. On X0 it sends the
westbound packet and on X1 the receiver keeps its 137-tick trace forever.
The date formula in `Eight.duration` uses just this two-command identity.
This contact certifies a **generated data bit**, independent of the
question of exhaustion.

## What a contact can tell us

Choose a first inspection a and any finite N. One calibration independent
of the starting tape works at all canonical visits k = a + 16i for
0 ≤ i ≤ N. At any such visit the two ranks for slot r are

    3k + 3r + 1       3k + 3r + 2           (0 ≤ r < 16).

For a fixed target word, translate the clock so both contacts are high
on the reference age for each slot. A phase correction at rank j changes
its contact and leaves all lower ranks alone. The rank groups fit
without overlap. The correction is independent of the orbit's actual
command history. Ranks measure the order of changes in the moving
clock. The physical spacing of the taps need not be fixed.

**Exact match.** For a target of length at most 15, all 32 highs
at a canonical visit are equivalent to the entire tape equaling that
target. If two tapes differ, consider the first slot where they disagree.
Changing a zero to a one flips the first contact. Removing a zero
flips the second. This includes the first absent slot after the target.

**First high or end.** Instead calibrate to sixteen zeros. As long as
the r earlier slots are present zeros, the next pair gives this table.

| Head | Guard | Actual slot |
| --- | --- | --- |
| low | either | one |
| high | high | zero |
| high | low | absent |

For any cyclic table, if a command consumes a one with r < 16 zeros
left, the next visit can use this pair to read the first appended bit
or detect an empty appendant. The proof is `Pattern.appended`.

The pair exists simultaneously on the moving clock. The [Solo](../solo/README.md)
port routes **one chosen contact** to site zero. Comparing the two
stationary outcomes uses two separate installations. The 32-contact
comparison is still an external read. A single chosen port preserves
every earlier rank on every tick.

## Exact scope of the halt result

For every cyclic table p, tape w, selected raw command count k and
distance index n, `Landing.occupancy` gives one finite installation
between fixed western period 137 and eastern zeros. It keeps the
literal header, every ordinary raw transition and the moving
occupancy contacts for all i ≤ k. The stationary three-high pattern
ever occurs iff the tape after k commands is empty, equivalently iff
the reader has no move at that launch. After exhaustion the construction
uses the usual virtual empty visits.

In symbols this is **∀p w k n, ∃installation**. Its preparation may need
to evaluate the source through k to get the date. A later halt can be
missed. An installation detecting an unknown halt time for all visits
is open.

On P=1011 with X0 the queue is a one and nine zeros at k=30. From
31 through 39 there are only zeros left. At 32 all eight zeros match
the terminal padding test and the occupancy alarm stays quiet.
The installation for 40 detects the actual empty tape. Absence of a
high among fourteen bits cannot be equated to actual exhaustion
throughout a raw run.

## Verification and replay

Import `Rule30.WatchHeadCanalLandingResult`. In
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing`
see `sampled`, `prior`, `borders`, `contacts`, `verdict`, `noMove`,
`Pattern.compare`, `Pattern.scan`, `Pattern.appended`, `Eight.alarm`,
`Eight.visits`, `Eight.generated`, `Eight.padding` and `Eight.terminal`.

```sh
make orbit_fast
python -m research watch_head_canal_landing
python -m unittest discover -s tests -p test_watch_head_canal_landing.py
```

The script runs the eight-rule source at the raw tag level. For
feasible full Rule 30 replays it uses the same rank adapter with
period-two headers. On input `10`, one deletion leaves the old zero
and the selected appendant. Two separate ports at offset one give
the following results. Times are absolute ticks.

| Appendant | Sampling tick | First head alarm | First guard alarm |
| --- | ---: | ---: | ---: |
| empty | 2 | silent | 3947 |
| 0 | 514 | silent | silent |
| 1 | 770 | 118205 | silent |

The replay checks silence through the prospective arrival time.
The all-time exclusion for the high branch comes from the Lean proof.
