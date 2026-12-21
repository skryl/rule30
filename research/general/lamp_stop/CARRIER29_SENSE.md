# A physical count selects the next count

The incoming lag `k` chooses which of two equal-length words supplies the
new lag. One raw cell holds `k>0` at a fixed age. Its value selects a
marker that steers every later bit pair. At the end of the instruction
the carrier returns to its ordinary form, ready to make the next decision.

| Incoming lag | Outgoing lag, measured in 29-tick units |
| --- | --- |
| Zero | Twice the count of ones in the second word |
| Positive | Twice the count of ones in the first word |

Both words can have arbitrary length `m`. The result can be zero or an
arbitrarily large even number. The test consumes the incoming count. The
selector preserves only its positive flag.

## Two runs that differ in one cell

```sh
make orbit_fast
python -m research.general.lamp_stop.carrier29_sense 101 000,110 111,000 00,10
python -m research.general.lamp_stop.carrier29_sense 101 000,110 111,000 00,10 --flip 0
```

The ordinary orbit starts with two ones in `101`. The first column of each
word pair is selected on a positive count. The diagnostic run changes one
site in the first decision after the sampler has recorded its original
value. Everything else, including all later commands, starts identically.

| Readout | Untouched | One intervention |
| --- | --- | --- |
| Initial lag | 2 | 2 |
| After `000,110` | 0 | 4 |
| After `111,000` | 0 | 6 |
| After `00,10` | 2 | 0 |

The choice of which bank to read in the second and third instructions
changes through ordinary Rule 30 evolution. No further intervention occurs.
Every readout uses a predetermined observation window on the same orbit.

## How the sign controls the tally

The [paired register](CARRIER29_PAIR.md) carries an arbitrary lag and a
bit `b` in the departure word. Two passive sections act on this pair.

| Section | Width in rays | Duration in ticks | Result |
| --- | ---: | ---: | --- |
| U | 481 | 344 + 29b | Add `b` to the lag |
| S | 763 | 573 | Complement `b` and retain the lag |

A fresh bit chooses their order. A one selects US, a zero selects SU.
Either way the marker changes polarity and the lag gains one exactly when
the fresh bit equals the entering marker. The two orders both occupy 1244
rays. A second fresh bit changes the marker back. Thus a pair `(x,y)`
adds `1+x−y` lag units when the incoming marker is set and `1−x+y` when
clear. Taking the reference date 29 ticks later per pair gives a signed
update, with an unchanged marker and a common 1863-tick reference.

```sh
python -m research.general.lamp_stop.carrier29_twist 1 1,101,000 0,11,01
```

This passive version loads explicit markers. Coordinates and clock phases
depend only on lengths. The result above is 2. At half-steps the replay
shows the complemented marker and the lag before the reference adjustment.

## Replacing the literal sign with a decision

At the nominal arrival time, a common receiver reads the clock or the
departure. At age 68, ray `n+97` holds the positive flag. At age 258,
ray `n+352` carries the selected full marker and a fresh zero lag.
The [single-site proof](../../../Rule30/LampStopCarrier29PairSenseTouchRun.lean)
shows that overriding the age-68 flag swaps the two markers, leaves their
arrival time unchanged, and preserves the rest of the installed program.

The program then applies the signed steps, releases the marker and adds a
second copy of each `x` and `y`. That makes the total contribution `1+2x`
or `1+2y`. Every possible result has at least one unit per pair, so the
construction advances the common reference by exactly that many units.
The output is now the chosen doubled count. Each datum appears twice in
the logical program. One appearance selects order and the other adds its
ordinary charge.

One instruction occupies `551+3918m` rays with reference duration
`402+2839m` ticks. The two counter words determine neither size nor
reference time. The finite board has a blank western exterior and a
period-35 eastern exterior. Unlike the standalone passive signed update,
the decision board uses inverse preparation for known common clock
intervals. The installation depends on the program and initial word length.
It does not compute the earlier tally or selected branch.

## Proof and limits

* [TwistOrder](../../../Rule30/LampStopCarrier29PairTwistOrder.lean) and
  [TwistBoard](../../../Rule30/LampStopCarrier29PairTwistBoard.lean) prove
  the equal-size signed steps and both marker polarities at every command.
* [SenseRun](../../../Rule30/LampStopCarrier29PairSenseRun.lean) gives the
  arrival of the generated sign and the reusable output after any controls.
* [SenseBank](../../../Rule30/LampStopCarrier29PairSenseBank.lean) proves
  the exact two-bank assignment as a physical count instruction. It can
  precede or follow existing [count programs](CARRIER29_REARM.md).
* [SenseTrace](../../../Rule30/LampStopCarrier29PairSenseTrace.lean) proves
  the one-cell intervention and all subsequent instruction effects on the
  fixed-exterior row.

Rays move right by one site per tick. Physical site `t−n` lies on ray
`n` at tick `t`. The replay decodes moving markers for inspection.
The subsequent choice takes place on the board itself. The bank program
has a finite sequence of fresh commands, a destructive positive test and
one unbounded lag. A count-preserving comparison, a second unbounded
address, an autonomous repeat and a stationary halt interface remain open.
