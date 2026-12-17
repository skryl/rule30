# Two adjacent lows at one fixed site

At site 11, compare each bit to zero and keep the previous bit.
**The first 00 reports termination.** On the
[Penta Pulse](../../penta/tempo/README.md) installation for any two-counter
machine and starting state, the pair occurs arbitrarily late if the
machine terminates and never occurs otherwise. The test covers all
ticks starting at zero, including the joins between transmissions.

The installation still uses an unbounded, input-specific western
side. Its constructor uses the appointment geometry of an external
moving reader. This simplifies the receiver while leaving a finite
autonomous installation open.

## Removing a false opening

The [three-sample receiver](../solo_fence/README.md)
reserved alternate samples for highs. Its last pilot sample, on tick
u, could be low. The next sample was free, so the pair crossing that
boundary could give a false positive.

Let r = 11−u be the selected moving tap. At its defining time the
moving frame first differs from the initial row at r when scanned
from the east. Rule 30 is left permutive. If only the initial bit
at r changes, the moving bit at r also changes and all rays farther
east are unaffected. The same ray therefore remains the first
difference. Material strictly west of the tap can change arbitrarily.

Restarting the pilot **at** u forces the last sample high. A change
in the tap voltage changes the launch timing, which the moving
reader compensates for automatically. It still reads the same command.
A k-tick westward flight now needs exactly 2k initial control cells
in this construction. It releases the next pilot one tick earlier.
At the receipt on tick R the previous station bit is zero and the
current bit is the complement of the launch. Tick R+1 is high.
There is no other 00 in the interval.

The control strip is determined by the geometry and strict prelaunch
samples on two adjacent moving rays. Each delivered bit comes from
a write by an earlier high on the same orbit. Changing only the actual
launch cell selects whether the pair occurs. The change has no effect
on any earlier station value. Subsequent stages on that edited
trajectory are outside the comparison.

## Why two samples are minimal here

Every stage includes the pilot substring 11111111101. Consequently
11, 10 and 01 all occur arbitrarily late, regardless of the job.
For any Boolean predicate on adjacent samples, the complete
classification is as follows.

* Accepting any of 11, 10 or 01 gives arbitrarily late hits on every job.
* Accepting only 00 gives arbitrarily late hits exactly on termination.
* Accepting no pair gives no hits.

Every one-sample occurrence predicate has an input-independent
answer on this column, even after an arbitrary cutoff. The lower
bound concerns this installation and this site.

## Raw comparisons

The small replay uses the source (1,01). The input 1 gives queues
1 → 1 → 01, while 10 gives 10 → 01 → 1. Both third heads are generated.
For these two inputs the eastern two-cell test field at sites 15 and
16 is 11 or 10 respectively. Each has its own western control. At
depth nine the pilot would end low. Retuning changes the initial tap
at ray 2 from high to low, keeps that ray selected and changes the
reader date by 35×128 ticks. The test takes an earlier whole-cycle
copy of each command on its verified 256-tick band.

| Input | Launch tick | Launch site | Polarity changes | Receipt | 00 start | With launch flip |
|---|---:|---:|---:|---:|---|---|
| 1 | 3584 | 3586 | 1811 | 7159 | None | 7158 |
| 10 | 640 | 642 | 317 | 1271 | 1270 | None |

The finite checks compare the first alarm opportunity after a flip.
In a separate four-flight installation with launches 1101, all-tick
scanning gives exactly the starts 16, 51 and 99. The universal
calendar is a Lean result.

## Proofs and tests

The namespace is `Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Pair`.

| Module suffix | Results |
|---|---|
| Tune | `aperture`, `tap`, `cut` |
| Ready and Detection | `Ready.quiet`, `Ready.classified`, `Ready.toggle` |
| Board and Alarm | `exact`, `joined`, `cofinal`, `literal`, `earliest` |
| Source | `current`, `generated` |
| Pulse | `Pulse.raw`, `Pulse.origin`, `Pulse.gate`, `Pulse.prior` |
| Short | `Pulse.pairs`, `Pulse.minimal` |

```sh
lake build Rule30.DoubleRelayBobbinTrackSoloFencePairShort
python3 -m research double_relay_bobbin_track_solo_fence_pair
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_solo_fence_pair.py'
```
