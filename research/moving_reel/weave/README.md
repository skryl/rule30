# Bobbin writes seen on a 143-tick clock

One finite Rule 30 patch can handle an arbitrary finite list of paired
bits. Any number of successful comparisons can precede the first
difference. Every comparison that is reached writes and consumes a
ternary residue in the ordinary Bobbin FIFO. The same value appears on
a moving Rule 30 bit and at two fixed clock samples. The detector reads
only `0011` at sites −2 through 1, every tick starting at initialization.

* If the first difference is at zero-based index `n`, the **first** report
  occurs at tick `477 + 143n`.
* If all pairs match, Bobbin remains nonempty forever and the detector
  stays dark forever.

This is an exhaustion equivalence for a restricted family of X/Y inputs.
The number of possible comparisons is bounded by input length. Each
possible request is prepared at initialization, including a fixed cold
one at the end. The encoding uses both bits through their sum and
identifies `01` with `10`. It does not search for the first difference.
A physical simulation of the full Bobbin queue and a sender for
unscheduled writes remain open.

## Ordinary Bobbin source

Use [Bobbin's FIFO](../../forward_loom_bobbin/fifo/README.md) of absolute one
positions modulo five. A live register contains five copies of 1.
At each pair `(a,b)`, surround it first with `4+2a+2b` copies of 3 to
the left and the remaining copies out of ten to the right. On the next
sweep use `4+a+b` on the left and the rest on the right. For each sweep
of delay substitute `3 → 333033` and `0 → 0` in future guards.
The resulting records are translated into X/Y words followed by one
literal zero. After two installation sweeps the first pair is ready.

| Pair | First phase | Written residue | Next phase | Register after reread |
|---|---:|---:|---:|---|
| 00 | 4 | 1 | 4 | Five 1s |
| 01 or 10 | 1 | 3 | 0 | Empty |
| 11 | 3 | 0 | 1 | Five 1s |

Each 3 increments the write phase once. Ten guard copies and, on
deletion, five generated 3s preserve phase zero for the next round.
A deleted register never returns, and remaining guards drain. A register
that survives all pairs alternates forever between five 1s and five 2s.

## Physical construction

The [Cascade receiver](../../compass_growth/counter_race_division/README.md) is
initialized with both comparison amounts zero. Pair `n` contributes
contact index `13n+2+a+b`. One closing contact has index `13L+2` at
length `L`. Both endpoints are identical for every input of the same
length. The left exterior has period 143 below `−14723−4576L`. The right
exterior is zero from site 159.

Let `E = 446 + 143n`. The incoming bit travels on site
`4 + t − E − 11(a+b)`. For each reached comparison it has the following
nine consecutive values from tick `E−11` through `E−3`.

| Written residue | Moving bit | Site 5 at E | Site 4 at E+11 |
|---:|---|---:|---:|
| 1 | 010101101 | 1 | 0 |
| 3 | 010101010 | 0 | 1 |
| 0 | 010101100 | 0 | 0 |

The actual contact is at `E+11(a+b)`. A cold contact restores the
receiver in eleven ticks with every remaining request still in place.
The fixed-clock samples verify the correspondence. They never gate the
detector. On a hot contact an experimental flip at site 4 advances the
first hit by three ticks, while a flip at 5 suppresses it through its
normal date. Neither edit is used in the autonomous execution.

## Verification

[Weave](../../../Rule30/MovingReelWeave.lean) and
[WeaveSource](../../../Rule30/MovingReelWeaveSource.lean) prove the two sweeps
and locate actual FIFO commands. [WeaveClock](../../../Rule30/MovingReelWeaveClock.lean)
proves exhaustion equivalence. [WeaveRun](../../../Rule30/MovingReelWeaveRun.lean)
and [WeaveRegister](../../../Rule30/MovingReelWeaveRegister.lean) prove regeneration,
first report, and the correspondence to newly written positions.
[WeavePulse](../../../Rule30/MovingReelWeavePulse.lean) and
[WeaveFamily](../../../Rule30/MovingReelWeaveFamily.lean) verify the wire, its
single-site causal test and the common patch bounds.

```sh
lake build Rule30.MovingReelWeaveFamily
python3 -m unittest tests.python.moving_reel.test_moving_reel_weave
python3 -m research moving_reel_weave 010 011 --source --full
python3 -m research moving_reel_weave 010 010 --source --full
```

For `010` against `011`, literal Bobbin empties at command 3,526,785.
Native AVX-512 replay found the three residues 1, 0, 3 and first hit
763. With 31 equal high pairs and a final difference it found first
hit 4,910. The matching 32-pair control was dark through tick 5,176.
The infinite quiet claim comes from Lean. The optional literal replay
expands exponentially, so longer examples use only the physical replay.
The default crop preserves every tested light cone. Use `--full` for
the full finite patch.
