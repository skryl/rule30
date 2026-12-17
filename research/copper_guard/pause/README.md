# Letting the detector know every hold

The [Rail observer](../../double_relay_bobbin_track/retry_rail/README.md) moves
east at each ordinary tick except at its geometric sequence of hold
dates. Suppose the moving observer can see a fixed neighborhood and
also receives a separate bit every tick reporting whether it held.

**A finite-state observer with this extra bit still cannot replace
the unbounded Rail calculation.** The reduction covers both the
first exact report and arbitrarily late positive reports. It allows
a computable initial state depending on the input.

This addresses an exception to [Guard Rail](../rail/README.md).
The hold bit can reveal a boundary even when all cells in view are
blank. The argument here allows that bit and uses a fixed aperture
and fixed transition table. It supplies no absolute time or rank.

## Why the extra pulses do not suffice

For a word w define A as its initial physical shift on the age-zero
master. Write G(k) for the entrance to geometric block k. Align the
actual observer with the master, so its tick G(k)−A corresponds to
G(k). The sequence of observed windows agrees exactly at all late
aligned times. There is one hold in each aligned block, at offset A.

With m states and radius r this holds from block 4A + 2r + 4m + 8
onward. The first A + 1 + 2m windows are entirely blank. Consequently
the hold pulse lies inside a long stretch of indistinguishable cells.

1. For analysis, start a temporary bit low each block. Raise it if any
   accepting state occurs within that block, even transiently. The
   joint count is n = 2m.
2. For n states the effect of another blank sample eventually cycles,
   with preperiod at most n and period dividing n!. A pulse at offset
   A < n is retained. Otherwise place it at n + ((A−n) mod n!).
3. The excess ordinary blanks are moved from before the pulse to after
   it. Both affected runs already have at least n ordinary blanks and
   change by a multiple of n!. This preserves the exact state and
   temporary bit at the end of each block.
4. There are at most n + n! canonical offsets. For
   each, at most m trajectories can stay disjoint along the common
   sequence of block maps. Store representative starting blocks,
   states and answers as finite advice. Simulate a new entry until it
   meets a representative, at which point the answers agree.

[The reduction](../../../Rule30/CopperGuardPauseFixed.lean) would give a
terminating two-counter halting test. The contradiction uses the
external CM2 undecidability theorem cited in
[Guard Suffix](../suffix/README.md). The published observer
retains unbounded arithmetic registers and is outside this result.

## Checks

| Lean files | Result |
|---|---|
| [Period](../../../Rule30/CopperGuardPause.lean), [Code](../../../Rule30/CopperGuardPauseCode.lean), [Word](../../../Rule30/CopperGuardPauseWord.lean) | Exact relocation inside a blank interval |
| [Clock](../../../Rule30/CopperGuardPauseClock.lean), [Sensor](../../../Rule30/CopperGuardPauseSensor.lean), [Front](../../../Rule30/CopperGuardPauseFront.lean) | True hold dates and physical blank prefix |
| [Alignment](../../../Rule30/CopperGuardPauseAlign.lean), [Advice](../../../Rule30/CopperGuardPauseAdvice.lean) | Exact states, transient acceptance and finite tests |

```sh
lake build Rule30.CopperGuardPauseFixed
make orbit_fast
python3 -m research copper_guard_pause
python3 -m unittest discover -s tests -p test_copper_guard_pause.py
```

The finite replay uses the exact return of a clipped moving frame.
In a width-W frame with blank eastern tail each bit has a period
dividing twice the common period of all bits to its east. Thus the
word returns after 2^W steps. At an aligned block date divisible by
this number, the shifted observation can be computed by applying
A inverse moving steps to the true encoded row, then stepping forward.
The master samples are computed independently with the forward runner
at reduced dates. Only reduced times are simulated numerically.

| Appendant | Input | Shift A | Hold offset after relocation, m=2 | First ink at radius 3 | Samples compared |
|---|---|---:|---:|---:|---:|
| Empty | Empty | 32 | 8 | 73 | 100 |
| Empty | 1 | 224 | 8 | 457 | 484 |
| 0 | 1 | 448 | 16 | 905 | 932 |

For each row, a separate exhaustive check compares all 128 combinations
of two-state ordinary and hold transitions on blank input, accepting
sets and starting states. The infinite claims are the Lean results.
