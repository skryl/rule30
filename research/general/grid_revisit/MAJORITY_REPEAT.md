# Reusing the high-digit write

The [high-digit receiver](MAJORITY_LEVER.md) can pass its newly written
neighbor D directly to a serial arithmetic program. Every later write can
drive another instruction. Changing a single intermediate register reverses
the final bit across any number of following XOR instructions.

The receiver uses an even first changed index `j(k)`. Proven statements
are conditional on that index being even. The executable examples use
`k = 0, 1, 3`. In each case the input row has two blank exteriors. Only
the literal pins vary across assignments to the same program.

## Two regimes on the same physical board

Let `a` be the weighted sum from the inputs after the first pin `b`.
The quotient is `2^k * a`. The example uses one such input of weight one,
so `a` is 0 or 1. Let `d` be a fixed initial data bit chosen with the
program.

* At `a = 0`, the register begins at `D = d XOR (NOT b)`. Its western
  neighbors are exactly the operands for the first instruction. After
  that instruction the new register and all remaining operands are
  already in place. Each Boolean instruction uses seven ticks and one
  of all 16 binary truth tables. Subtracting the incoming bit from a
  little-endian word uses three ticks per digit and leaves the final
  borrow in the same register. Conditional triple-subtraction programs
  can also start here.
* For **every odd** `a`, the newly written D and every subsequent cell
  along the moving control line are independent of `b`. This statement
  covers the serial program interval on the finite board. It also holds
  forever on the corresponding untruncated stock. The odd case can
  change the operands. There is no claim that it executes the original
  commands or that it blocks signals at slower moving sites.
* Other enabled arrivals are also possible. For a serial program of
  `m` ticks the current sufficient spacing is
  `a = 2^(2m+3) * r` with any natural `r`. Higher counts at this spacing
  leave all required cells in exactly the same state at entry. The cost is
  exponential in program length for nonzero `r`. A general even count
  need not recover the program.

On an even index the control at D is on the earliest westbound edge of the
marker. Nothing farther west at the time D is written can depend on the
marker. On the odd-count branch the generated high bit masks the marker
at D too. This gives a causal proof of blocking on the whole line.

## One run

```sh
python -m research.general.grid_revisit.grid_revisit_majority_repeat
python -m research.general.grid_revisit.grid_revisit_majority_repeat --flip-stage 2
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority_repeat.py'
```

The default program toggles, subtracts from `000`, toggles, holds and
toggles. The first displayed bit is D. The remaining bits are the five
successive writes. Each pair of rows differs at one literal input site.

| High digit | Marker pin | Initial tick | Initial site | Six raw bits |
| ---: | ---: | ---: | ---: | --- |
| 0 | 0 | 2672 | −1317 | 011001 |
| 0 | 1 | 2672 | −1317 | 100110 |
| 1 | 0 | 2768 | −1221 | 000101 |
| 1 | 1 | 2768 | −1221 | 000101 |

The data-dependent time and moving observation line matter. This is a
repeatable arithmetic handoff, not a stationary halt signal.

The Lean modules are `GridRevisitMajorityHigherRepeat`, `HigherScript`,
`HigherPins` and `HigherReuse`. In the namespace
`Rule30.Grid.Revisit.Majority.Higher.Lever.Repeat`, see `enabled` for
the complete entry port, `muted` for the odd-count branch, `again`
for arbitrary prefixes and remainder programs, `reuse` for the XOR
intervention and `triple` for the conditional arithmetic handoff.
