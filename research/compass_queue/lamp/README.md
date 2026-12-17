# A local alarm for a selected cyclic tag command

The alarm watches ordinary site 1 continuously from tick zero. It reports
when eight consecutive bits, in chronological order, spell `01000010`.
For any cyclic tag program, a single selected command can drive this
alarm on the same orbit that executes the [Queue](../overview/README.md).
A positive result repeats forever every 17 ticks. A negative result
excludes the word at this site for all time.

The encoder specifies which launch to read. For example, select a
command after $a$ leading zeroes. Its actual head may be one, zero, or
empty. The same tap and capture strobe work for all three possibilities
and every remaining tape. No timing information goes to the detector.

This covers a prescribed launch. It leaves the problem of finding a
marked command at **arbitrary execution depth** open.

## Reading one literal

Write $P$ for the program's strobe period and $E$ for the initial Queue
launch age. Suppose that a later launch has address $j$ and tape $w$.
After another $3\cdot2^j$ strobes, tap $j+1$ is one exactly when
$w$ begins with one.

* Zero advances to the next address in that many strobes, leaving
  the tap blank.
* One advances in only $2^j$ strobes. The remaining $2^{j+1}$ strobes
  complement the blank tap.
* Empty advances to the next empty address and also leaves the tap blank.

The sample remains valid at offsets differing by a multiple of
$2^{j+2}$. For $a$ leading zeroes, use tap $3a+1$ and capture strobe
$u=3(8^{a+1}-1)/7$ relative to the initial launch. When the selected
phase is marked, `observe` identifies the resulting word with the marked
event in that source configuration. On tapes $0^a b 0^r$ with a single
variable bit $b$, `exact` proves equivalence to an eventual marked
event anywhere in the computation. If $b=0$ there is never a one,
and if $b=1$ the selected command is marked.

## From a tap to the alarm

Let $d=Pu$, $M=5(P(E+u)+36)+34$, $C=6M+27$ and $F=d+36+10M$.
The [installation](../../../Rule30/CompassQueueLampBoard.lean) retains the
entire Queue at and above the chosen tap in the right-moving frame.
At tick $d$ the literal occupies site $C$. Sites $C-34$ through $C-1$
hold the common word `0x186ffff9f` with the least significant bit
at the lowest site. The lower rail is prepared by inversion.

After sixteen ticks, the 13 sites beginning at $C-18$ hold one of
the following [return modes](../../../Rule30/CompassQueueLampTap.lean).

| Captured bit | Possible packed values |
| --- | --- |
| 0 | 4521 |
| 1 | 3613, 7709 |

The proof allows arbitrary bits above $C$. In particular, if we keep
only the lower half up to $C-1$ at capture and start another run with
any replacement upper half, its alarm reports exactly the replacement
bit at $C$. This is the theorem `causal`. The primary orbit needs no
cell interventions.

The [return](../../quad/lamp/README.md) takes a further 20 ticks to turn, then
moves six sites left every ten ticks. For a one, the spatial word
`1100110000101011` on sites −14 through 1 occurs exactly at $F+17i$,
and the temporal word starts exactly at $F+1+17i$, for $i\ge0$.
Neither occurs at the specified location for a zero. The proofs
exclude early appearances even while the sample is being computed.

The [encoding](../../../Rule30/CompassQueueLampEncoding.lean) has a fixed
period-816 left exterior and a blank right exterior. The
[recalibration](../splice/README.md) supplies every subsequent
Queue tap and a full marked-event observer on the same trajectory.
That general observer still needs the calibration and unbounded
comparisons. Only the selected sample has this local detector.

## Why this still has a deadline

For **any** row blank from site $z$ onward, the certificate
`Armed x d m` implies $17d+917<z$. Indeed the guard has a one at
$6m-7$ at tick $d$, which needs a nonblank cell at or above
$6m-7-d$ initially. The return proof requires $m\ge 3(d+36)+46$.
Thus the same certificate cannot cover arbitrarily late captures on
a fixed input. This restriction concerns this certificate. It does
not rule out a different physical return. Word occurrences at other
sites are also unrestricted.

## Replay

```sh
make preload_fast orbit_fast
python3 -m research compass_queue_lamp --word 0 --diagnostic
python3 -m research compass_queue_lamp --word 1 --diagnostic
python3 -m research compass_queue_lamp --word 01 --leading 1
python3 -m unittest discover -s tests -p test_compass_queue_lamp.py
lake build Rule30.CompassQueueLampCommand
```

The [replay](compass_queue_lamp.py) constructs the finite cone needed
by the observations and checks every tick through $F+42$ by default.
The default program has one empty appendant. Input `0` gives no hit
through tick 15,114. Input `1` gives starts at 18,273, 18,290 and
18,307. The optional diagnostic runs a separate experiment that flips
exactly the captured cell. The tests also exhaust all 1,024 higher
extensions of the 35-cell aperture affecting the 13-cell result.

## Lean results

All names below are in `Rule30.Rotor.Front.Pair.Compass.Queue.Lamp`.

| Module | Main theorems |
| --- | --- |
| [Tap](../../../Rule30/CompassQueueLampTap.lean) | `packet`, `emission` |
| [Event](../../../Rule30/CompassQueueLampEvent.lean) | `Contact.ready`, `Armed.heard`, `Armed.spatial` |
| [Setup](../../../Rule30/CompassQueueLampSetup.lean) | `preserved`, `capture`, `reports` |
| [Clock](../../../Rule30/CompassQueueLampClock.lean) | `changed`, `witness` |
| [Mark](../../../Rule30/CompassQueueLampMark.lean) | `head`, `sampled`, `deadline` |
| [Board](../../../Rule30/CompassQueueLampBoard.lean) | `observer`, `tapped`, `signal`, `command`, `causal` |
| [Encoding](../../../Rule30/CompassQueueLampEncoding.lean) | `lower`, `higher`, `encoded` |
| [Command](../../../Rule30/CompassQueueLampCommand.lean) | `rotated`, `observe`, `exact` |
