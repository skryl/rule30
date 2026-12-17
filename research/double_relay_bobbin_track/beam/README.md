# Repeating 0110 and an appointed fixed receiver

On a [Quiet](../quiet/README.md) orbit every sufficiently
late positive command creates a train of actual 0110 packets. One train
repeats forever on a fixed band of right-moving rays. Three such bands
can share a period on the **same installed orbit** as a fixed station.
The station at site 73 watches for five consecutive zeros. For the
[latch](../latch_reader/README.md) it accepts exactly
when all three chosen commands are positive.

The appointment is external. Choose the first command index `k` and
compute the read schedule through `k+20` from the preceding raw samples.
The first two samples at `k` and `k+10` enable the western gate. The
last input remains live. No date or phase is supplied to the detector
at site 73. A new command choice generally needs a new initial patch.

## Moving signal

Write `y = tap(j+1)` and let `t` be the Quiet date for command `j`,
including any finite number of skipped opportunities at each command.
Site `a = y+t` carries the actual command bit. All sites strictly to the
east have the reference pair at offsets −1 and 0 in the moving frame,
with zeros elsewhere. In particular, at least `j+2` blank cells follow
the bit. These facts use the divisibility of the pair age by `2^(j+1)`.

While the gap lasts, the bit moves one site east per tick. A high
toggles each of the two cells immediately behind it in that frame.
For `4m+6 ≤ j` there is a phase `q` equal to 0 or 1 and one orientation
giving `m+1` packets. For every `i = 0,…,m` put
`s = t+q+2i` and `p = a+q+2i`. The following observations hold.

* The four sites `p−2,…,p+1` at time `s` read 0110, or the four ticks
  `s,…,s+3` at site `p+1` read 0110. The orientation stays fixed.
* Both orientations also have 011 at `p+1` on the first three ticks
  followed by 0 at `p+2` on the fourth tick. This common test excludes
  a low on the underlying ray. A bare 0110 elsewhere has no such guarantee.
* A one-cell flip at `(t,a)` toggles the existence of the train.

[QuietBeam](../../../Rule30/DoubleRelayBobbinTrackQuietBeam.lean) and
[QuietBeamRun](../../../Rule30/DoubleRelayBobbinTrackQuietBeamRun.lean) prove the
local result. [QuietBeamLock](../../../Rule30/DoubleRelayBobbinTrackQuietBeamLock.lean)
proves endless repetitions at `(s+d r,p+d r)` for every nonnegative
integer `r`, with `d=2^(j+4)`. The coordinates move at speed +1.
[LatchBeam](../../../Rule30/DoubleRelayBobbinTrackLatchBeam.lean) and
[LatchBeamLock](../../../Rule30/DoubleRelayBobbinTrackLatchBeamLock.lean)
give three channels at `k,k+10,k+20`, with common period `2^(k+24)`.
Without missed opportunities the first member at terminal cycle returns
has pair age `6·2^(k+40i)`. These are physical repetitions after the
correct contacts are acquired. Unsynchronized raw appearances can alias.

## One tick earlier

At `T=t−1` the upper rays from `y+1` through −2 are high. To see this,
ray 0 is always high. A low at −2 on the next row forces its previous bit
high since it XORs with a high. Descend one ray at a time. Ray `y`
therefore carries exactly the **complement** of the upcoming command.
[QuietLead](../../../Rule30/DoubleRelayBobbinTrackQuietLead.lean) proves this for
every rank including zero.

Mount this complement on the [Welcome](../../watch_head_canal/welcome/README.md)
port at `J=19·hops(T,n)+46`, where `n` is arbitrary additional distance.
Translate the entire upper source by `J−T−y`. The original command
reappears at `(T+1,J+1)`. The western plate is the standard 137-periodic
Steer medium outside a finite patch. The eastern exterior is blank.
The initializer [QuietDock](../../../Rule30/DoubleRelayBobbinTrackQuietDock.lean)
uses only the two adjacent moving input rays at ticks **strictly before T**
to construct the western patch by inversion. Its final target beyond
the gate is filled with placeholder zeros. The installed upper input is
unchanged. Neither the complement at T nor its future head is a parameter.

[QuietPort](../../../Rule30/DoubleRelayBobbinTrackQuietPort.lean) preserves every
earlier read ray at every tick, with the same retry schedule when read
back in translated coordinates. A positive command gives the first
five-zero window at site 73 starting at `Welcome.arrival(T,n)+43`.
A negative command leaves that site on its original background forever.
[QuietVeto](../../../Rule30/DoubleRelayBobbinTrackQuietVeto.lean) changes only
site J at time T on a diagnostic copy, then continues ordinary Rule 30.
This inverts both the next decoded command and the stationary alarm.

## Three contacts

The [Latch port](../../../Rule30/DoubleRelayBobbinTrackLatchPort.lean) uses the
two earlier reads as a single external enable bit. When disabled, move
the source one additional site east and reserve a single ray to its west
for a fixed high at the port. [QuietClamp](../../../Rule30/DoubleRelayBobbinTrackQuietClamp.lean)
proves the same strict-past restriction on this preparation. All three
actual contacts remain present even in the disabled branch. The earlier
two read dates are strictly below T.

The western plate could change the two rays needed for the packet
orientation. Each new ray adds at most one period doubling because the
moving-frame rule is permutive in that ray. [QuietCycles](../../../Rule30/DoubleRelayBobbinTrackQuietCycles.lean)
and [LatchStation](../../../Rule30/DoubleRelayBobbinTrackLatchStation.lean)
therefore recover exactly the common period above, even with the plate.

`Latch.Port.paired` equates the three repeating channels and the stationary
alarm for a designated window. `Latch.Port.sound` excludes false alarms
for nonhalting executions. `Latch.Script.station` gives a halting
equivalence for the compiled two-counter script, existentially quantifying
the appointed command beyond any prescribed bound. The quantifier is
essential. The construction does not yet route every command on one
installation or replace the external reader.

## Replay

Run `make orbit_fast` and `python -m research double_relay_bobbin_track_beam`.
Starting from tape 1 with rules `000001` and ε, the first command writes
the tested bit. The sixth subsequent command reads it. The replay records
all earlier reads, the port, moving packets and every tick at 73 from
the same initial row. Each intervention is a fresh diagnostic run.

| Last bit written | Enabled | Flip | (T, J) | Next head | Repeated 0110 | First 00000 finishes |
|---|---|---|---|---|---|---|
| 1 | yes | no | (378, 16595) | 1 | vertical | 56851 |
| 1 | yes | yes | (378, 16595) | 0 | absent | absent |
| 1 | no | no | (378, 16595) | 1 | spatial | absent |
| 0 | yes | no | (250, 11066) | 0 | absent | absent |
| 0 | yes | yes | (250, 11066) | 1 | vertical | 37808 |

Here the period is 1024 ticks. The finite replay checks absence through
the site-zero delivery date. The unbounded negative follows in Lean.

The tests also run the actual 40-command latch from the singleton X0.
Its first three positives occur at commands 0, 10 and 20. The last
appointment is at tick 6291450, site 270532800. For this large case
`schedule` samples the earlier rays using their exact periods.
`handoff` starts at the restored port row, reconstructs its upper suffix
from the raw pair and verifies the next command and the first westbound
Steer packet 136 ticks later. The flip selects the eastbound branch.
This last check uses a cut of the orbit and omits the long flight to 73.
