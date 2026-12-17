# Three consecutive lows at site 11

A single unedited Rule 30 orbit sends an unbounded sequence of
generated cyclic-tag bits to the same site. **Test for 000 at site 11
on every tick.** From startup, those three samples match exactly at
positive receipts. A low launch leaves the detector quiet. Each
positive result survives a check of the intervening ticks, with no
extra openings at stage boundaries.

The orbit needs a dedicated infinite western installation. Its bits
are computable from finite histories when the job data are computable.
Generating the west uses command times and positions that can
[disclose the queue](../post_dovetail_writer/README.md).
The detector has no access to these coordinates. A periodic or finite
preparation for the unbounded run is still open.

## The physical channel

Let T be a launch tick and A = 11+k its site. The data travels
west k cells in k ticks. Write u = T−k and R = T+k. The control
uses exactly 2k+1 initial sites immediately west of ray 11−u.
Number the initial sites from site 11 westward, starting at zero.
Each observation of a cell at site i on tick t has a westernmost
initial dependency at depth 11−i+t. Rule 30 is permutive in that
initial bit. Once the higher rays are fixed, exactly one choice
gives the requested observation.

* At depths u+1+2j for 0 ≤ j < k, make the cell just west of the
  data low on tick T+j. The next data bit is the current bit XOR
  the cell two sites to its west. The polarity can change many
  times. Two opposite launches remain opposite at every step.
* At depths u+2, u+4, …, R−2, make site 11 high at the tick equal
  to the depth. These highs keep the receiver quiet during the flight.
* At depths R and R+1, compute the two initial cells that make
  site 11 low at both ticks **if the launch were high**. The
  predecessor at site 11 on tick R−1 is already low. The actual
  bit at tick R is the complement of the launch. A triple low at
  R−1 therefore requires precisely a high.

[The compiler](../../../Rule30/DoubleRelayBobbinTrackSoloFencePlan.lean) can
start on a blank western patch. It needs the geometry and two short
histories on rays 11−u and 12−u through tick T−1. A high at launch
absorbs its unknown eastern neighbor in the local OR, giving the extra
tick for the final calibration. [The proof](../../../Rule30/DoubleRelayBobbinTrackSoloFenceCausal.lean)
identifies this calculation with **every bit** of the corresponding
interval on the final infinite row.

Changing the physical launch cell alone leaves every site-11
observation before R unchanged. Setting it to either value sets the
triple-low verdict at R−1. Later readings on that modified run can
differ. The guarantee of no other alarm starts applies to the unedited
orbit.

## Repeating the operation

After any protected prefix ending just before tick B, provisionally
make the site-11 trace repeat 1111111110. This pilot has no consecutive
lows. Nine highs force the eastern neighbor low on the tenth tick,
independently of its exterior. Inverting the recurrence gives a
[western pattern](../../../Rule30/DoubleRelayBobbinTrackSoloFenceTexture.lean)
whose phase advances by two every 31 sites. It supplies a finite
witness against each moving return of duration P·2ʲ when 31 does not
divide P. All the moving clock taps can therefore be recovered.

For initial queue w choose the report at slot B + 100 + |w|. The
requested command rank may exceed the slot. Its actual tap at ray
11−u is deep enough that the pilot lasts at least 20 ticks. Keep
everything from that ray eastward. Install the flight to its west,
then start the next pilot at R+2. The joins cannot create an extra
000. The pilot ends with at most one low, the first free sample is
followed by a high, and the new pilot starts high.

Earlier measurements remain unchanged. At any finite depth d the
installed bit is already fixed by stage d+1. The final row has a
moving reader for every command. Each selected launch is a digit
appended by an earlier physical high on this same row. For a source
whose report slots become permanently positive exactly on termination,
the stationary detector fires arbitrarily late exactly on termination.
A nonzero B also permits a previously installed circuit. The first
two detector samples from B are high, so even a triple straddling this
initial boundary is excluded.

## Lean and raw checks

Names below use the namespace
`Rule30.DoubleRelay.Bobbin.Track.Solo.Fence`.

| Result | Proof |
|---|---|
| Moving clock after an arbitrary prefix | `Stage.plays`, `Stage.change`, `Stage.margin` |
| Propagation and launch edits | `Wire.across`, `Job.toggle`, `Job.noAdvance`, `Job.voltage` |
| Strict-past construction | `Wire.load`, `Wire.unique`, `Job.literal` |
| All ticks and all subsequent stages | `Job.exact`, `Job.joined`, `Job.cofinal` |
| Earlier generated data on the same orbit | `Job.current`, `Job.commands`, `Job.generated` |

```sh
lake build Rule30.DoubleRelayBobbinTrackSoloFenceCausal
python3 -m research double_relay_bobbin_track_solo_fence
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_solo_fence.py'
```

The generated examples use the same source (1,01) at rank two.
The initial words occupy site 13 onward. The western installations
differ. The replay omits whole 256-tick cycles on a verified moving
tap band for an earlier instance of the same command. It installs a
single short flight for each row and checks every receiver tick by
ordinary Rule 30.

| Initial | Current | Launch tick | Site | Polarity changes | Receipt | Alarm start |
|---|---|---:|---:|---:|---:|---|
| 1 | 01 | 3584 | 3575 | 1751 | 7148 | None |
| 11 | 101 | 27264 | 27255 | 13701 | 54508 | 54507 |

Changing the launch alone in the first example activates the detector
at 7147. Changing it in the second removes the alarm at 54507.
A separate four-flight check on one row gives launches 0111 and
exactly three alarm starts at 52, 79 and 102. The tests also compare
the strict-past controls with independent raw samples. The unbounded
result and the longer calendar are proved in Lean.
