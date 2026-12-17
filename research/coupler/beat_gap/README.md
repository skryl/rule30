# A forbidden range of speeds for Beat

Consider a Rule 30 orbit which agrees with the [Beat clock](../beat/README.md)
at all sites to the west of a first mismatch. Write `d(t)` for the site
of the first mismatch at tick `t`. Assume such a site exists at every
tick. Then **one** of two estimates holds.

* From some tick `t` onward, every `n ≥ 0` satisfies
  `5(d(t+n) − d(t)) ≤ 3n+93`.
* For every `t,n ≥ 0`, we have
  `5(d(t+n) − d(t)) ≥ 6n−41`.

Consequently the first mismatch cannot remain between any line of
slope `2/3` and any line of slope `1`. More precisely, suppose

```
2t + l ≤ 3d(t)      and      d(t) ≤ t + u
```

at all ticks from zero through `N`. Then
`N ≤ 45u − 30d(0) + 531 − 5l`. This finite-duration estimate lets a
separate argument supply the lower and upper bounds. For example,
the [silence theorem](../../general/beat_reach/README.md) forces the first inequality, and
a finite disturbance of the clock can affect no site beyond its
original right edge plus time.

## Certificate

The state is the clock phase at the mismatch and the next twelve
actual bits to the east. This gives `80 × 4096 = 327680` states. The
clock determines every earlier site and the actual bit at the mismatch
must be the complement of its clock bit. A single Rule 30 step gives
a signed displacement `s` and a set of possible successor states.
Every unspecified eastern cell remains free.

The [ledger](../../../Rule30/CouplerBeatLedger.lean) assigns a class and an
integer potential to every state. Its 80 binary trees use 1,736 leaves
in total. Each branch examines the next eastern bit starting from the
nearest. The slow class has 327,324 states with potentials in `0..93`.
The fast class has 356 states with potentials in `0..41`, encoded by
adding 1024.

For every transition the Lean kernel verifies the following
inequalities using the old and new potentials `v,w`.

| Transition | Checked condition |
|---|---|
| Slow to slow | `w + 5s ≤ v + 3` |
| Slow to fast | Impossible |
| Fast to fast | `w + 6 ≤ v + 5s` |
| Fast to slow | Allowed |

When a short prefix does not settle the inequality the checker splits
on the next bit, rejecting any branch still unresolved when it runs
out of fuel. The proof of soundness applies to arbitrary physical rows.
Adding the inequalities cancels all internal potentials. The class can
change at most once, yielding the estimates above. A fast initial state
alone gives no guarantee of infinite fast motion.

## Reproduction

[CouplerBeatTree](../../../Rule30/CouplerBeatTree.lean) defines the checker.
[CouplerBeatVerify](../../../Rule30/CouplerBeatVerify.lean) proves its soundness.
[CouplerBeatSpeed](../../../Rule30/CouplerBeatSpeed.lean) establishes both speed
bounds and [CouplerBeatGap](../../../Rule30/CouplerBeatGap.lean) excludes the
intermediate range with explicit constants.

`coupler_beat_gap.py` independently regenerates the trees by propagating
the required potentials backward to a fixed point. Its scalar check
explores 2,882 adaptive prefixes. Python and the native runner are used
for reproduction and orbit examples. Neither supplies a Lean proof step.

```sh
lake build Rule30.CouplerBeatGap
python3 -m research coupler_beat_gap
python3 -m unittest discover -s tests -p 'test_coupler_beat_gap.py'
```

The result limits how a quiet receiver can coexist with active data.
It does not establish the existence of an infinite fast trajectory
or provide an arbitrary cyclic tag encoder.
