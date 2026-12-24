# A physical address switch and a nine-cell arrival signal

Set two cells of a fixed periodic Rule 30 background to encode
arbitrary nonnegative integers `k` and `l`. Watch the nine fixed
sites −1910 through −1902 in increasing order. On the first
appearance of

```text
001000010
```

the answer to **k ≤ l** is one tick away. On that next tick
site −1902 itself holds the answer. Nothing changes the evolution
after the initial row.

| Case | First tick at the station | Next value at −1902 |
|---|---:|---:|
| k ≤ l | 980k + 1953 | 1 |
| l < k | 980l + 2081 | 0 |

For instance, set k = 2 and l = 1. The word first arrives at tick
3061 and the result is zero at tick 3062. The timing formulas are
proofs about the run. The receiver only checks for the word, then
samples one bit.

The [Lean comparison](../../../Rule30/CouplerStripeSwitchResult.lean)
covers every input size. This is an autonomous comparison and
priority operation. A halt test for arbitrary programs on this
layout remains open.

## Two input lanes

The background has a 980-cell spatial period. Its seven-tick
moving histories are in the
[verified table](../../../Rule30/CouplerStripeSwitchTable.lean).
Use the same periodic exterior to the west and east.

| Literal | Site | Idle | Active |
|---|---:|---:|---:|
| A[i] | 980i | 1 | 0 |
| B[i] | 980i + 15 | 0 | 1 |

For the comparison, activate just A[k] and B[l].
For general finite input sets, take the least occupied index.
The answer is one when A is present there, including a tie.
The nine-cell word occurs somewhere in spacetime **if and only
if at least one lane is occupied**. With both lanes empty, no
position ever contains that word.

With data present we use the *first* appearance at the indicated
station. Later appearances and other locations have no prescribed
meaning. At the first arrival the cell immediately to the east
already holds the negated answer. The final two bits of the word
are `10`. The ordinary local rule therefore inverts the neighboring
bit and writes the answer at −1902. There is no moving read head,
input-dependent waiting counter or emulation of the comparison
outside the row.

## Two physical decisions

To see how the addressing works, use moving coordinate `j`, which
means ordinary site `j−t` at tick `t`. A guard is a coordinate
that stays zero from some tick onward. Its eastern neighbor can
retain old state. Each tick the rules there give

```text
memory' = memory XOR control
```

where the control is two cells west of the memory. The six-input
switch starts with independent bits at these sites.

| Input | u | v | a | b | c | d |
|---|---:|---:|---:|---:|---:|---:|
| Coordinate | −1 | 0 | 15 | 16 | 17 | 18 |

Fill the other sites through 49 from the background. The eastern
tail is arbitrary. The individual switch replay uses blanks there.

At tick one the cell at coordinate zero computes `u OR v` and
coordinate 16 computes `a OR b`. The first result determines
whether the first guarded memory is at **16 or 49**. Besides the
selected memory position, the inputs determine a bit D.

| u | v | cd | First memory | D |
|---|---|---|---:|---|
| 1 | Either | Either | 16 | 0 |
| 0 | 1 | Either | 16 | a OR b |
| 0 | 0 | 00 | 49 | 1 |
| 0 | 0 | 01 | 49 | (NOT a) AND b |
| 0 | 0 | 10 | 49 | a XOR b |
| 0 | 0 | 11 | 49 | a NAND b |

At tick 350 and every seventh tick thereafter, the selected
memory holds D on the near route and its complement on the far
route. On the far route, site 16 has settled into the same
seven-phase trace for all data. The programmed answer can still
survive at 49.

That stored waveform now determines the next guard. The new
memory performs the same conditional update forever.

| First memory | D | Next gap | Second memory |
|---:|---:|---:|---:|
| 16 | 0 | 124 | 140 |
| 16 | 1 | 221 | 237 |
| 49 | 0 | 44 | 93 |
| 49 | 1 | 8 | 57 |

For every tick t ≥ 1900, the second memory at t + 7 equals its
value at t XOR D. All sites to its west repeat after seven ticks.
With D = 1, it is the first differing coordinate when comparing
those two moving rows. Neither address is chosen by a scheduler.
The two guards are the first two permanently low sites starting
at zero. Every intervening column has a high within seven ticks,
once the strip has settled.

## How the switch handles an unbounded address

In the two-lane encoding the first occupied pair at index n has
`u=0, v=NOT A[n], a=B[n], b=0, c=d=1`. All earlier blocks are
unchanged background. The actual computation yields D = 1 on
either route. It puts the first seven-tick difference at 980n + 57
when A is set and at 980n + 237 otherwise.

[Changing one site](../../../Rule30/CouplerStripeSwitchDistance.lean)
at coordinate zero can move that first difference from
980n + 237 to 57 for any n. Both locations are statements about
the evolving row for every sufficiently late tick. The station
does not calculate or track either location.

The [fixed-site proof](../../../Rule30/CouplerStripeSwitchSignal.lean)
checks the spatial word on the actual moving histories before
these differences. The absence proof covers all seven phases
of all 980 idle positions. The active proof excludes every
earlier observation in the selected strip. It then reads the
two possible local contexts, including the next Rule 30 write.

## Verification

The [clock](../../../Rule30/CouplerStripeSwitchClock.lean) and
[profile](../../../Rule30/CouplerStripeSwitchProfile.lean) proofs
propagate a temporal word through the next cell whenever its
western neighbor goes high. The high erases any dependence on
that cell's earlier value. The
[finite light cone](../../../Rule30/CouplerStripeSwitchLoad.lean)
establishes the selected value for all 64 assignments. The
[recurrence proof](../../../Rule30/CouplerStripeSwitchCycle.lean)
establishes all subsequent writes. All candidate tables are
checked by Lean's kernel.

```sh
lake build Rule30.CouplerStripeSwitchDistance
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_switch
python3 -m research.coupler.stripe_switch.coupler_stripe_switch 2 1
python3 -m research.coupler.stripe_switch.coupler_stripe_switch --table
```

The [replay](coupler_stripe_switch.py) uses unmodified initial
rows and ordinary forward evolution. The finite search horizon in
a test only bounds the test. The mathematical signal has no
deadline.
