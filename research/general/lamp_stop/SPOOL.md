# A fitted alarm for the cross-lane phase

**The initial preparation exposes the answer.** This construction shows
that a physical carry can reverse a stationary oscillator outcome. It
also identifies an obstruction to using this particular receiver for
unknown answers. The carry gives the phase after a fixed pass. No tag
halt criterion follows.

The moving coordinate labelled `a` means physical site `a + t` at
tick `t`. Load the [cross-lane ribbon](../../../Rule30/TrackSpoolCrossOrbit.lean)
with word `w`, followed by one extra true lane. The extra lane takes in
the accumulated phase `p`, high exactly for an even number of zero
letters. With radius `r`, choose any order
`d ≥ (75 + 20r)(length(w) + 1)` and set

- release age `s = 30 × 2^d − 12`
- moving coordinate `a = 40s + 320`
- physical contact `F = a + s`

A [fitted western input](../../../Rule30/LampStopSpoolRibbon.lean)
preserves all useful lanes at every age. The initial row has fixed
periodic tails and a finite patch. In
[Spool.fixed](../../../Rule30/LampStopSpoolAlarm.lean), the stationary
detector sees `0010` on sites −3 through 0 for the first time at
`130s + 961` if `p = 1`. When `p = 0` the normal 13-tick waveform
persists forever.

## The final three ticks

Each row below is in increasing site order and centered on F. A bar
over the phase means its complement.

| Tick | Sites | Ordinary orbit |
| --- | --- | --- |
| s − 3 | F − 3 to F + 3 | 1 p p̄ 0 1 p̄ 1 |
| s − 2 | F − 2 to F + 2 | 0 1 p 1 0 |
| s − 1 | F − 1 to F + 1 | 1 0 p̄ |
| s | F | p |

The [gate](../../../Rule30/LampStopSpoolGate.lean) writes, clears and
recovers the phase. On a separate copy toggle just site F at tick
`s − 2`. One tick later only F + 1 differs. At release the receiver
plate still agrees and F has the opposite phase.
[Spool.reversal](../../../Rule30/LampStopSpoolEdit.lean) proves the
opposite eventual alarm result, including the entire history. This
intervention diagnoses causal dependence. Neither the encoder nor the
ordinary orbit uses an intervention.

## Why a common western patch fails

The 32 bits at F − 32 through F − 1 must equal `0x6663bc` in order of
increasing significance at release. For any eastern continuation, just
12 further ticks produce the complement of the tap at both F + 12 − 20
and F + 12 − 22. Only the first five eastern bits can affect those two
cells, so the local check has 32 cases. The return theorem then forces
the same complement at **initial** sites a − 20 and a − 22 whenever
the return covers them. [Spool.noCommon](../../../Rule30/LampStopSpoolPlate.lean)
shows that no change to the separator, useful lanes or final suffix
can repair this plate at this age under the same coverage hypothesis.

For the particular extra true lane, even radius one forces site a − 4
to hold p initially. This holds for *every* choice of the other western
bits satisfying the contact and eastern data constraints, by
[Compatible.exposed](../../../Rule30/LampStopSpoolConstraint.lean).
Changing the fitting algorithm alone therefore cannot remove the leak.

## Reproduce the local checks

```sh
python -m research.general.lamp_stop.spool 10101
python -m unittest discover -s tests/python/general -p test_lamp_stop_spool.py
```

The script computes the exact inverse prefix starting at the return,
then uses the packed runner to check the gate, single edit and plate
shadow forward. It also replays a small synthetic receiver from age
13. The full astronomical trajectory is covered by the Lean proofs.
