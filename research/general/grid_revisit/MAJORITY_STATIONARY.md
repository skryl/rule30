# The first moving failure switches a stationary instruction

On the [original 48-tick board](MAJORITY_SCAN.md) the trigger from
[the failed transition](MAJORITY_TRIPLE.md) selects a one- or two-tick
read at absolute site zero. The times to test for each candidate
valuation follow from the weights alone. At that site a separate
higher digit affects the selected operand and result exactly on the
two-tick branch. Lean covers every valuation and every amount of
additional memory.

The branch is a physical sensitivity statement. The raw value that
arrives depends on the cells east of the triggered ray. There is no
claim that reading a single site without a clock recognizes the count
or its valuation. For an all-time detector of a different event on
the same kind of count see [the shifted panel](MAJORITY_SHIFT.md).

## Geometry

Write `N` for the weighted sum with the leading flag set to zero.
Take any positive `N = 2^k (2m+1)`. Let `j` be the first pin that
changes in the 48-tick register after `2^k` periods. The first changed
pin of the actual count is the same `j`, by the dyadic law. Retain the
first `j+3` memory cells or more. At relative age `floor(j/2)+2`
after the end of the count train, one of the two cells of the actual
first broken beat differs from the normal beat.

If the record has `n` weights of sum `S`, put

```text
U = 2236 + 534 n + 608 S + j
```

The trigger at time `T` occupies site `T−U`. Restoring that single
bit to normal on a diagnostic run gives a rightmost difference at
`T−U`. Under Rule 30 every such difference advances east by one
site per tick, with agreement everywhere farther east. This proves
that site zero first differs at time `U`, then site one at time
`U+1`. The variable release time cancels. This argument also applies
at any station `i ≥ 0` by adding `i` to both times.

## What happens at site zero

Let `x` be the actual row at time `U+1` and let `b=x(1)`. The next
ordinary update at site zero is

```text
x(−1) XOR b XOR ((NOT b) AND x(0)).
```

The incoming signal therefore switches whether the current value
`x(0)` contributes to the next one. More strongly, the
[fixed-site XOR law](../../../Rule30/GridWireHead.lean) gives a
recurring update that always reuses the current value.

| b | Elapsed time | Operand XORed into x(0) |
|---|---:|---|
| 0 | 1 | x(−1) |
| 1 | 2 | x(−2) XOR NOT x(−1) |

The corresponding bit of the diagnostic row always selects the
other delay. The selected result can agree across these two runs.
To isolate the effect on actual data, change just the memory bit
at `j+3` at the end of the count train, keeping the other memory
bits unchanged. Its rightmost difference is three rays behind the
trigger. It reaches `−2` at `U+1` without touching the selector.
This second change flips the selected operand and the result
exactly for delay two. The XOR across the four trials is therefore
one for each of the two outputs.

Alternatively, cut the retained memory immediately after `j+2`
and append literal cells. The first literal is now on the required
ray. Its initial site is `−(U+3)`. The unmodified stationary
instruction uses it according to the same rule. For a longer sequence
of appended cells the update times always advance one or two ticks,
so each successive pair contains at least one independently effective
operand. Every fixed time and every diagnostic edit in these statements
has an explicit location. Choosing the schedule of future instructions
independently remains open.

## Replays and proofs

```sh
python -m research.general.grid_revisit.grid_revisit_majority_stationary 8
python -m research.general.grid_revisit.grid_revisit_majority_switch 8
python -m research.general.grid_revisit.grid_revisit_majority_switch 8 --last 8 --literal
```

For the default weights 1, 2, 4, 8, the count 8 gives `j=6`. AVX-512
records the trigger at tick 9131 and site −4367. The first changes
at sites 0 and 1 occur at ticks 13498 and 13499. The actual update
selects one tick. The repaired trial selects two and uses the extra bit.
Only the real trajectory supplies the claimed computation. The other
trials test causal dependence.

* [Board](../../../Rule30/GridRevisitMajorityHigherTripleBoard.lean)
  connects the terminal triple to the weighted input.
* [Front](../../../Rule30/GridRevisitMajorityHigherTripleFront.lean)
  and [Switch](../../../Rule30/GridRevisitMajorityHigherTripleSwitch.lean)
  prove arrival and the update at a fixed tick.
* [Cross](../../../Rule30/GridRevisitMajorityHigherTripleCross.lean)
  and [Program](../../../Rule30/GridRevisitMajorityHigherTripleProgram.lean)
  prove the two-input test and the continuing chain.
* [Relay](../../../Rule30/GridRevisitMajorityHigherTripleRelay.lean)
  and [Applied](../../../Rule30/GridRevisitMajorityHigherTripleApplied.lean)
  specialize to the actual finite board with blank exteriors.
