# One initially low contact across a whole Track width

[Return](../study_return/README.md) gives two related inputs one shared deadline.
Now every allowed input of the same width has the same clock speed,
the same capture tick T and the same site J. Even the **initial bit at
J−T is always zero**. The later reading distinguishes two generated
phase-four heads.

## Quantifiers

Fix payload `00100`, height `h ≥ 0`, width `N = 5·2^h`, any number
of extra full periods and any station distance parameter. For **every**
binary word of length N with positions 0 and `4·2^h` low, let b be the
letter at position `2·2^h`. Positions count from zero. All other letters
are free. [cover and common](../../../Rule30/TrackGatherResult.lean) prove the
following on one undisturbed Rule 30 orbit per input.

* At raw command `k = 40N−20` the original tape has been consumed.
  The generated head equals `!b`. A moving cell reads b strictly inside
  that command. This earlier date varies with the input.
* At T the same ray reaches J and reads b again. The entire half-line
  west of J agrees across every input at that time. An isolated change
  to the earlier probe also changes the later contact.
* The site-73 detector sees five consecutive zeros exactly on halting
  inputs. For `b=0` the source first empties at command `40N` and the
  receiver regenerates a westbound pair. For `b=1` the source runs
  forever and the station stays on its prescribed clock forever.

The [mounted board](../../../Rule30/TrackGatherMount.lean) loads the literal
96-bit table and a copy of the input with its free slot cleared.
Both choices of b use the same calibration for these surrounding
letters. [Recovery](../../../Rule30/TrackGatherEdges.lean) proves different
inputs have different initial rows. [Gate](../../../Rule30/TrackGatherGate.lean)
links the stationary detector to the halting predicate.

## Two searches

Use rank `r = 3k+1` and base period `P = 2^(96+N)`. Replacing the
free letter by one adds `D = 7·2^a` strobes to the initial queue age,
where `a = 24·(2·2^h)+1`. Sample the origin waveform every D strobes.
It starts low and flips after `L = 2^(r−a)` samples.

[Search](../../../Rule30/TrackGatherSearch.lean) finds three consecutive samples
`001` with two bisections, each using `r−a` rounds.

1. XOR each sample with its index parity. This sequence still flips
   after L samples because L is even. Bisect opposite endpoints to
   obtain an adjacent change, hence two identical original samples.
   If they are high, advance L to obtain two lows.
2. Keep two lows at the left of a bracket and a high at its right.
   Check two adjacent central samples. A high becomes the new right
   endpoint. Otherwise the two lows start the new bracket.

[Panel](../../../Rule30/TrackGatherPanel.lean) shifts the clock origin by one
common amount for both alternatives. They now start on the first and
second zeros of that triple. The shared capture time is

```
T = P · (D + (2^157 + extra) · 2^(r+1))
```

The delay advances the triple by one sample plus full periods.
[Probe](../../../Rule30/TrackGatherProbe.lean) chooses one of two offsets inside
the actual generated command, 1 or `1+2^r` strobes after opening.
The offset depends on the surrounding letters through a polarity
sample, and works for either b. [Window](../../../Rule30/TrackGatherWindow.lean)
bounds the earlier read strictly inside its command and before T.

## Limits

The command index is known from the width. The waveform already
distinguishes the two alternatives after D strobes, before the
generated command. The western receiver is prepared to listen later.
Its finite adapter can vary across inputs. A probe edit reaches J but
can also disturb the receiver. The construction does not authenticate
an unknown command, prove the earlier command is indispensable to
the ordinary alarm, or supply a universal halt detector.

## Replay

```sh
make orbit_fast
python -m research track_gather
python -m unittest discover -s tests -p 'test_track_gather.py'
lake build Rule30.TrackGatherResult
```

The full-size dates use arithmetic only. A separate accelerated
rank-seven fixture uses a period-one rail and source rules `0,1`,
without the full header. Two panels require different probe offsets.
All four runs start low on the selected ray. Probes occur at ticks
524 and 3466 on one panel, 396 and 3338 on the other. Capture is always
at tick 3586, site 155979. Both `01` inputs produce five zeros at
tick 536899. Neither `11` input does through tick 537151.
