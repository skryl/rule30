# A zero test that writes the next count

A single Rule 30 orbit can apply any finite sequence of the following
operations to one unbounded natural number. Each instruction starts and
ends in the same count representation. The command sequence is supplied
in advance. Rule 30 selects which value a conditional assignment writes.

| Instruction | Input condition | New count | First raw pin |
|---|---|---|---|
| Shift by `d` | `d ≥ −1`, `i+d ≥ 0` | `i+d` | `i = 0` |
| Assign `u,v` | Any `i` | `u` if zero, `v` otherwise | `i > 0` |

A common capacity `N` pays for any `d+1 ≤ N` or `u+v ≤ N`. The
constants `u` and `v` are nonnegative. Each instruction takes
`2016 + 1392N` ticks and advances `2972 + 2080N` rays. At capacity 2,
that is 4800 ticks and 7132 rays. A ray numbered `r` passes through
site `origin + t − r` at time `t`.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio_branch 0 2 2,0 1 -1 0,1
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio_branch 3 2 2,0 1 -1 0,1
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_pair_trio*.py'
```

Both runs use the same four instructions. In the first, the initial
zero causes the first assignment to write 2. In the second, the initial
3 causes that assignment to write 0. The two results survive an
increment followed by a decrement and select different outputs at the
last assignment.

| Operation | Starting at 0 | Starting at 3 |
|---|---|---|
| Assign 2,0 | 0 → 2 | 3 → 0 |
| Shift +1 | 2 → 3 | 0 → 1 |
| Shift −1 | 3 → 2 | 1 → 0 |
| Assign 0,1 | 2 → 1 | 0 → 0 |
| Every idle report | Low | High |

The installer uses only the initial number and the list of instructions.
It does no intermediate arithmetic on the live count. In particular,
installation succeeds even for an illegal decrement at zero. Such a
transition is outside this theorem. The reference evaluator checks the
results **after** ordinary forward simulation. The default runner selects
AVX-512 when available.

## How one command works

The stored number `i` is the trace `Q^(4i) F` in chronological order.
Here `Q = 200212201220` lasts 12 ticks, and
`F = 20020201222121222012201220` is an extended version of marker O₂.
The trits encode the boundary history of a binary Rule 30 configuration.

1. The [echo switch](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoSwitchRecover.lean)
   exposes a single raw bit at +216 ticks, +278 rays. For a shift it
   preserves the count. For an assignment, positive input becomes
   `Q^4 F` and zero becomes O₃. This takes 408 ticks and 632 rays.
2. A common bank of 426 rays consumes 22 pulses over 264 ticks.
   It sends `Q^(4i) F` to `Q^(4i) M₁` and O₃ to `Q^4 M₀`.
   Thus the assignment has a live Boolean marker and count 1. The
   shift has marker M₁ and the entire original count.
3. A series of [counted three-state commands](TWENTY_THREE_PAIR_TRIO.md)
   converts this marker into a variable number of pulses. Put `r=N−u−v`.
   For a shift set `u=0` and `v=d+1`. Use the word
   `0^(8r) 1 0^(8u) 011 0^(8v) 01`. Its gain is
   `88+116N+4w` pulses with `w=u` for M₀ or `w=v` for M₁.
   The shared timing consumes `92+116N` pulses. The net change is
   `w−1` units. This spends the assignment's count 1 or translates
   the original shift count.
4. The fixed 354-ray, 240-tick recoder restores the extended marker F.
   Both outcomes expose exactly the same prescribed continuation.

This is a physical link from the tested value to a later instruction.
The assignment discards the old positive magnitude. The shift retains
that magnitude and has a raw zero report.

## Raw observation and infinite idle

At an instruction starting at time `t`, ray `n`, the bit at
`t+216+48j`, ray `n+278`, equals the instruction type bit (shift 0,
assignment 1) while `j<i`. At `j=i` it is the complement. The first
sample alone gives the raw pin in the table. The replay reads additional
samples to display the integer. Its grid uses a conservative bound from
the input and program length. These readings never drive the updates.

Every legal finite program uses a finite replacement on the same
632-cell periodic west and blank east. The replacement's bound
depends on the initial count, capacity and program length. It can
include precomputed timing corrections extending beyond the nominal
command words. The one-position edit guarantee for the elementary
three-state stream does not extend to whole branch programs here.

After the script, a common passive idle field preserves the final
count indefinitely. Each idle cycle lasts 408 ticks, moves 632 rays
and emits another raw zero report. Successive reports are 224 sites
farther west. Reading these scheduled moving cells still requires a
reader. The construction supplies neither a stationary all-time halt
alarm nor an unbounded program with a data-dependent instruction pointer.

## Lean proof map

All modules below have prefix
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPairTrio`.

* `Words`, `Choose`, `Echo` and `Bare` prove balanced conditional
  pulse production, debit, and the extended count interface.
* `Recover` and `Bank` give the two marker routes and common debit.
* `Branch` proves a single complete command, including its geometry.
* `BranchRun` composes finite scripts and proves indefinite idle.
* `BranchStock` constructs the initial tape and verifies that the
  precomputed timing correction ends in the literal periodic stock.
* `BranchPhysical` proves the common backgrounds, every raw instruction
  pin and every idle report using `Rule30.run`.
* `BranchRead` proves the full delay code at each command and idle.
