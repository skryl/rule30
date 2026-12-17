# Two consecutive zeros at a fixed site

Watch site 0 continuously. Report as soon as two consecutive samples
are both zero. The reported tick is the second sample. This test needs
one previous bit. It needs no start pulse, moving coordinate, clock
phase or deadline.

[Flight.detects](../../../Rule30/CopperGuardOctaveLayout.lean) proves that
this test reads any of the sixteen two-input Boolean operations after a
transmission of unbounded distance. A false answer gives eternal silence
and a working recurrent NAND gate. A separate result bounds the delay
obtainable with the original Quick western boundary, even if one controls
the entire eastern half of the initial row.

## A remote input reaches the detector

Choose a distance parameter `n`, a truth table `g` from 0 to 15, and any
finite suffix. The only sites depending on the operands are
`934 + 15n` and `936 + 15n`. These sites literally hold `a` and `b`.
The western background has period 155 and a fixed absolute phase.
The eastern background is zero. The finite patch includes the suffix
and a terminating one.

| Tick | What happens in the autonomous orbit |
| --- | --- |
| Before `D = 4242 + 70n` | Site 0 repeats `1111110`. There is no adjacent zero pair. |
| `D` | Site 6 holds the generated [Seven carrier](../../../Rule30/QuickJumpSource.lean). |
| `D` through `D + 9` | Site 0 reads `1110111110` for direct polarity or `1010101110` for inverted polarity. |
| `D + 9` | Site 1 holds bit `a + 2b` of `g`. The western rail is at [Decade](../../../Rule30/QuickDecade.lean) phase nine. |
| `D + 10` | A true answer closes the first `00`. A false answer raises site 0 and enters the recurrent ten-tick processor. |

All commands above are consequences of one printed row. The polarity
depends on the truth table alone. There are no changes to the row during
execution. The first report at `4252 + 70n` is a proved consequence of
the geometry. The detector keeps no counter. This is still a **scheduled
computation**. The construction does not establish detection of a signal
generated at an unknown time by an arbitrary program.

[Flight.diagnostic](../../../Rule30/CopperGuardOctaveRemote.lean) checks causal
dependence separately. Toggling just site 6 at `D` exchanges a first report
ten ticks later with silence forever. The two polarities both tolerate
that diagnostic edit. Only the counterfactual run uses the intervention.

| Proof | Contents |
| --- | --- |
| [Bridge](../../../Rule30/CopperGuardOctaveBridge.lean) | Finite truth table, lifting to every eastern word sharing the received prefix, and exact physical rail evolution |
| [Alarm](../../../Rule30/CopperGuardOctaveAlarm.lean) | First report or permanent silence from the local handoff |
| [Remote](../../../Rule30/CopperGuardOctaveRemote.lean) | Real carrier, whole flight, later NAND passes and the single-site diagnostic |
| [Layout](../../../Rule30/CopperGuardOctaveLayout.lean) | Literal operands, common periodic backgrounds, arbitrary suffix, exact first report |

## The eight-tick Quick boundary alone

Take any row agreeing with [Quick.wall](../../../Rule30/QuickClock.lean) on sites
at or west of 0 at phase `p`. The right side can be any infinite bit
sequence. Let `d = 7 - (p mod 8)`. Read sites 1 through 7 after `d` ordinary
Rule 30 ticks. Write their values as `x1` through `x7`.

* If `x1 = 1`, the first report ends at `d + 1`.
* Otherwise, if `x2 x3 x4 = 001` and `NAND(x5, x6 OR x7)` holds, it ends at
  `d + 9`.
* Otherwise, the detector stays silent forever. By `d + 9` the system is
  inside the reusable Quick register invariant.

The second alternative cannot occur for initial phases 0 through 3.
Consequently every possible first report ends by tick 12. This bound
is sharp. At phase four, print the low-site-first ten-bit word of
`19 + 32a + 128b` at sites 1 through 10. The detector first reports at
tick 12 exactly for NAND of the two literal bits at sites 6 and 8.
The rest of the east is arbitrary.

The upper bound is specific to this western boundary and this detector.
Flight uses a different western patch during transmission and the
ten-tick Decade processor after arrival.

| Proof | Contents |
| --- | --- |
| [Octave](../../../Rule30/CopperGuardOctave.lean) | Western clock until a low phase is disturbed |
| [Mask](../../../Rule30/CopperGuardOctaveMask.lean) | Seven-bit preimages safe for both possible eastern boundary values at each step |
| [Run](../../../Rule30/CopperGuardOctaveRun.lean) | Repeated physical NAND for arbitrary eastern continuations |
| [Decision](../../../Rule30/CopperGuardOctaveDecision.lean) | First and second low phases, including permanent silence |
| [Limit](../../../Rule30/CopperGuardOctaveLimit.lean) | Twelve-tick upper bound and the usual phase-zero case |
| [Sharp](../../../Rule30/CopperGuardOctaveSharp.lean) | Phase-four two-input NAND attaining that bound |

## Reproduce

```sh
lake build Rule30.CopperGuardOctaveLayout Rule30.CopperGuardOctaveSharp
python3 -m research copper_guard_octave
python3 -m unittest discover -s tests -p test_copper_guard_octave.py
```

The replay uses the ordinary Rule 30 runner on a full causal cone for
all 64 gate/input pairs and separately repeats each with the diagnostic
edit. It checks finite prefixes. The infinite silence and recurrence
claims come from the Lean proofs.
