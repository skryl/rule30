# A generated seven-symbol guard after arbitrarily many writes

This family connects a cyclic tag program with two nonempty
appendants to the same stationary [187-site alarm](../generated/README.md).
Each run includes at least `2m` consecutive three-bit writes. On the
surviving input an unbounded-size tape keeps circulating through real
reads and writes. The detector stays silent forever.

The construction is still a single prepared opportunity. The encoder
uses the input length and leading bit. For these particular inputs
the leading bit determines the outcome.

## Source

Take appendants `(101, 000)`, input `b 1^(2m) 0`, and `m ≥ 2`. The
source guard is **phase zero with head prefix 0001010**.
Write A for `101` and Z for `000`. After `K = 2m + 2` commands the
initial tape has been consumed. All `2m` interior ones have made actual
writes, alternating Z and A.

| b | Tape at K, phase zero | Subsequent complete passes |
|---|---|---|
| 0 | (ZA)ᵐ | (ZZ)ᵐ then empty |
| 1 | A(ZA)ᵐ | (AA)ᵐ⁺¹ then (ZZAA)ᵐ⁺¹, repeating at phase one |

On zero the guard first holds at K. Every one on the generated tape
reads the zero appendant, and the tape empties at `K + 12m`. On one,
each AA block at phase one writes ZZ then AA. The resulting ZZAA
block writes another ZZAA every pass. Lean checks guard absence even
inside each block, including at the joins. The source guard is
equivalent to eventual exhaustion on this family.

## Physical read and veto

The Binary clock uses two physical ticks per clock unit and reads
the six raw program cells `101000`. The selected launch on the
terminating branch occurs at

```text
B = 103 · (1 + 64 + … + 64^(m−1))
T = 2^(K+2) · (B + 1) + 2
```

Here B is the bijective binary value of (ZA)ᵐ. The simulator has the
actual Binary state and parse at this launch. Its rank K + 1 tap is
at site 31 and reads zero. The unique move costs `3 · 2^K` clock
units. The alarm first fires at T + 72. On the other input, site 31
at T is high and command K launches strictly later.

| m | Prior consecutive writes | Positive launch T | First alarm |
|---|---:|---:|---:|
| 2 | 4 | 1,714,178 | 1,714,250 |
| 3 | 6 | 438,870,018 | 438,870,090 |
| 4 | 8 | 112,350,887,938 | 112,350,888,010 |

The two finite patches share periodic exteriors. They may differ on
many initial sites. At T the **entire physical rows differ only at
site 31**. Changing that one site on a diagnostic copy switches the
complete future to the quiet run, and excludes every low-head Binary
parse on the edited row at T. The ordinary runs need no edits.

To exclude accidental early reports the construction uses a quiet
reference, phase nine through −3 with header 101 and blank east.
One moving-frame tick compensates for parity when needed. Before
contact a blank exterior, then a twelve-cell mismatch with the
reference wall, then the downstream pulse test rule out earlier
occurrences. The full word is sampled at every tick from time zero.

## Verification

- [Block rewrites](../../../Rule30/QueueVetoRewriteBlocks.lean) and
  [source behavior](../../../Rule30/QueueVetoRewriteSource.lean)
- [Repeated Binary writes](../../../Rule30/QueueVetoRewriteWrites.lean)
  and [physical timing](../../../Rule30/QueueVetoRewriteTiming.lean)
- [Approach](../../../Rule30/QueueVetoRewritePast.lean),
  [row exchange](../../../Rule30/QueueVetoRewriteAlarm.lean) and
  [veto](../../../Rule30/QueueVetoRewriteControl.lean)
- [Simulation, exact contact and correctness](../../../Rule30/QueueVetoRewriteResult.lean)

```sh
lake build Rule30.QueueVetoRewriteControl
python3 -m unittest discover -s tests -p 'test_queue_veto_rewrite.py'
python3 -m research queue_veto_rewrite
```

The replay sums individual command costs, checks one entire recurring
pass, finds reference taps, rewinds the final approach and compares
ordinary and edited receiver cones. It uses `n = m − 2`. The proof
covers the approach before those cones and all future ticks.
