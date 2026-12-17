# Physical unary counters on the open Swift receiver

The [open receiver](../solo/README.md) can send a word whose
length depends on the incoming bit. On one ordinary Rule 30 orbit
six high cells east of site 220 suffice for **five complete unary
increments** in the finite test below. A separate observation of the
same orbit increments **two counters by two** in each of two rounds.
A phase register also permits decrement and a local zero test.
Counting a second zero contact on the same station gives a
[transfer between counters and a restart](../transfer/README.md).

A [three-contact variant](../bounce/README.md) shortens the
restart to two turns and permits a direct test with a blank east.

These statements concern specific CM2 programs. The table
computations are finite experiments. Lean proves the station behavior
for all turns and the counter interpretations under explicit conditions
on the pickups. The unbounded physical return for
[arbitrary CM2 programs](../boot/README.md) remains open.

## A growing word

Take P = 69537. The input of turn j is site 220 at time Pj. The
destination table (0,0,3,1) and the entire western supply are fixed.
[Profile.pulses](../../../Rule30/PentaTollSwiftBootSoloClock.lean) proves that
site −3 at offsets 353 and 354 carries the input b and its complement.
Count the first bit every time and the second only when high. Thus
a low sends 01 and a high sends 1. Both measurements precede the next
pickup. These pulses come from the orbit itself.

Start the queue with a zero followed by m ones. For each turn compare
the head with the actual pickup, remove the head and append the word
sent on that turn. This check is performed after the simulation.
It has no effect on the row.

* [Grow.exactOrder](../../../Rule30/PentaTollSwiftBootSoloOrder.lean) identifies
  a successful test with the equality at every turn boundary

      consumed pickups ++ pending word = seed ++ pulses sent.

* [Grow.generations](../../../Rule30/PentaTollSwiftBootSoloCount.lean) proves
  that the first n rounds pass exactly when site 220 reads consecutive
  blocks of the form 0 followed by m, m+1, …, m+n−1 ones. The pending
  word at that point is 0 followed by m+n ones. The same criterion
  holds for an infinite orbit. The finite western installation is
  sufficient for each finite test by `Grow.trial_iff`.
* [Grow.Ordered.counter](../../../Rule30/PentaTollSwiftBootSoloMachine.lean)
  gives the corresponding source state every three instructions of
  the CM2 loop `incX, incY, decY 0` starting at (X,Y) = (m,0).
  At each complete round the program counter and Y are both zero.

## Five consecutive increments

With site 220 low, raise 222, 225, 227, 228, 229 and **182920**.
All other initial sites east of 220 are low. The first fifteen
turns form the following five complete blocks.

| Round | Turns | Actual pickups | Actual site −3 word sent |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 01 |
| 1 | 1–2 | 01 | 011 |
| 2 | 3–5 | 011 | 0111 |
| 3 | 6–9 | 0111 | 01111 |
| 4 | 10–14 | 01111 | 011111 |

The next two pickups are 01. The pending word after turn 14 is the
fifth output. This does not establish the rest of its return.

Removing only site 182920 gives 00101100111 through turn 10. The
first mismatch is turn 7. With that site present and site 220 high,
the first seventeen pickups are 11110111111111011. A singleton
high queue fails on turn 4. Both controls use the same western supply.
A second short patch with highs at 223, 225, 226, 228 and 231
gives 00101100101 and 11111111101 respectively.

## Two simultaneous counter updates

Now read site 4 at offsets 344, 345 and 346. Its levels are b, ¬b, ¬b
on every turn by [Twin.triple](../../../Rule30/PentaTollSwiftBootSoloTwin.lean).
Count the first bit and each later high. A low sends 011 and a high
sends 1. Two adjacent words, each a zero followed by a unary counter,
therefore gain two ones each.

[Twin.equivalent](../../../Rule30/PentaTollSwiftBootSoloTwinFIFO.lean)
proves that complete rounds of raw pickups are equivalent to the
ordered return of the input and all preceding pulse words.
`Twin.Ordered.balance` gives the queue equation at every complete
round boundary. For initial counts m and m+1, `Twin.two` shows that
two rounds of the single-counter experiment give one round of this
one. [Twin.Ordered.counters](../../../Rule30/PentaTollSwiftBootSoloMachine.lean)
identifies the source states every six instructions of
`incX, incX, incX, incY, incY, decX 0`.

| X,Y | High sites above 220 | First two rounds of pickups | Pending X,Y |
| --- | --- | --- | --- |
| 0,0 | 221, 228 | 00 · 011011 | 4,4 |
| 0,1 | 222, 225, 227, 228, 229, 182920 | 001 · 0110111 | 4,5 |
| 0,1 | 222, 223, 225, 227, 228, 229, 230 | 001 · 0110111 | 4,5 |
| 1,0 | 221, 222, 224, 225, 227, 228, 231 | 010 · 0111011 | 5,4 |
| 1,1 | 223, 224, 225, 226, 228, 229, 230 | 0101 · 01110111 | 5,5 |

The two rows starting at (0,1) differ immediately after the two complete rounds.
The next pickup is respectively 0 and 1. In particular the third
round already fails on the short patch.

## Decrement and zero

[Phase.step](../../../Rule30/PentaTollSwiftBootSoloPhase.lean) allows any
Boolean update of a one-bit register q from q and b on each open
turn. Set the destination table to (0,4,0,4), so q starts low and
thereafter equals the preceding pickup. This installation is
independent of the counter and the number of turns.

[Down.live](../../../Rule30/PentaTollSwiftBootSoloDown.lean) gives these three
physical contacts for every turn and every finite eastern word.

| Site | Offset | Level | Meaning of a high |
| --- | --- | --- | --- |
| 2 | 344 | ¬b | Send 0 |
| 2 | 345 | q AND b | Send 1 |
| 3 | 348 | ¬q AND ¬b | Report zero |

Write X as X ones followed by 0. Starting with q low, the first one
is dropped. Every other one and the final delimiter are sent.
[Starts.decrement](../../../Rule30/PentaTollSwiftBootSoloDownWord.lean)
proves this update and that q resets low at the next boundary.
Only the empty run of ones produces a zero report.

[Down.exactTape](../../../Rule30/PentaTollSwiftBootSoloDownRun.lean) shows
that a seed and a complete sequence of physical returns are exactly
the successive unary blocks X through zero. On that finite condition,
`Down.alarm` gives the **first** high among the site-3 samples at
offset 348. Its turn is (X+1)(X+2)/2 − 1. The
[stationary detector](../sync/README.md) gives the same
event at the start of this turn, excluding any earlier hit even
between turns. The unfiltered site 3 can vary between samples.
The CM2 program `decX 0` first reaches a missing instruction after
X+1 steps, with arbitrary unchanged Y.

| X | Initial highs at and east of 220 | Site 220 through one extra pickup | First report |
| --- | --- | --- | --- |
| 0 | none | 01 | 348 |
| 1 | 220, 225, 226, 227 | 1001 | 139422 |
| 2 | 220, 223, 101890 | 1101001 | 348033 |
| 3 | 220, 224, 225, 226, 211700 | 11101101001 | 626181 |

For X = 3, removing only site 211700 gives 11101101111. The first
mismatch occurs on turn 8 and there is no zero pulse in the ten
tested turns. Interpreting the X = 1 row as X = 2 fails on turn 1.
The site-3 contact reports on the physical sequence, so its
interpretation as a halt depends on checking the input and returns.

## Replay

Build `orbit_fast` and `preload_fast` before running these commands.
The reported pickup string includes one final observation after the
completed turns. The Python tests check the restored western region,
packets and pulses directly. The large raw cones are outside the Lean
kernel checks.

```sh
python3 -B -m research penta_toll_swift_boot_solo 222 225 227 228 229 182920 --grow 0 --turns 16
python3 -B -m research penta_toll_swift_boot_solo 222 225 227 228 229 --grow 0 --turns 10
python3 -B -m research penta_toll_swift_boot_solo 223 225 226 228 231 --grow 0 --turns 10
python3 -B -m research penta_toll_swift_boot_solo 221 228 --twin 0 0 --turns 8
python3 -B -m research penta_toll_swift_boot_solo 222 225 227 228 229 182920 --twin 0 1 --turns 10
python3 -B -m research penta_toll_swift_boot_solo 222 223 225 227 228 229 230 --twin 0 1 --turns 10
python3 -B -m research penta_toll_swift_boot_solo 221 222 224 225 227 228 231 --twin 1 0 --turns 10
python3 -B -m research penta_toll_swift_boot_solo 223 224 225 226 228 229 230 --twin 1 1 --turns 12
python3 -B -m research penta_toll_swift_boot_down 0
python3 -B -m research penta_toll_swift_boot_down 1 225 226 227
python3 -B -m research penta_toll_swift_boot_down 2 223 101890
python3 -B -m research penta_toll_swift_boot_down 3 224 225 226 211700
python3 -B -m research penta_toll_swift_boot_down 3 224 225 226
python3 -B -m research penta_toll_swift_boot_down 2 225 226 227
```

The [bounded edit criterion](../sparse/README.md) explains
what would suffice to upgrade arbitrarily long tests to one infinite
orbit. The six high cells used here were chosen in a finite search.
No uniform bound over all horizons is known.
