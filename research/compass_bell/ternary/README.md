# All 256 three-input gates share a clock and an operand

Choose any Boolean function f of three bits and any nonnegative n.
One Rule 30 row presents x, y and z at three literal sites. After
270 ticks, a moving register holds **x and f(x,y,z)**. Four additions
return the pair at new coordinates. The row performs n such turns and
releases the high bit to a fixed receiver.

Watch **01 at sites 0 and 1 on every tick**, including installation,
all the additions and release. There are exactly two outcomes.

| Value of f(x,y,z) | First 01 |
| --- | --- |
| 1 | Tick 359 + 120n |
| 0 | Never |

For a fixed n, every gate and every input uses the same row outside
33 consecutive sites. Each operand occupies one fixed site even when
the selected function ignores that operand. A separate one-cell
experiment can reverse the verdict at any turn, with arbitrarily many
turns before and after it.

## Installation

Use the [staggered register](../../watch/stagger/README.md) with both counts
4n+1, the usual eight preliminary blocks and the empty accumulator
program. Thus 4n+9 copies of 1992 take twelve bits each starting at
site 1. The payload begins at O = 109 + 48n. The two backgrounds
have periods 155 and 1.

Index the truth table by x + 2y + 4z. For example, the value at
input 110 is bit three. Let g be the corresponding eight-bit integer.
The [base table](compass_bell_aperture_ternary.py) supplies a single
33-bit constant indexed only by g. Write the following word low
bit first at O.

```
BASES[g] | (x << 1) | (y << 17) | (z << 18)
```

The bases were found by enumerating odd words with three clear
sites. For each candidate, use all eight assignments of sites 1,
17 and 18. Prepend one twelve-bit block, apply ten three-tick passes
and repeat for nine blocks. Keep a candidate if every result agrees
on its low 43 bits with a staggered word of marker one and low digit
x. Assemble the eight high digits into its opcode. The final
certificate checks the complete table directly.

## Physical states

Write v = f(x,y,z). For turn j with 0 ≤ j < n let t = 270 + 120j.
At the start of that turn there are 4(n−j) blocks left. At each of
the following visits let k be the remaining number of blocks and
O′ = 1 + 12k. The low digit u is at O′+22 and the high digit b is
at O′+35. Sites O′+17 and O′+21 carry NOT u and u respectively.

| Tick | k | u | b |
| --- | ---: | --- | --- |
| t | 4(n−j) | x | v |
| t+30 | 4(n−j)−1 | NOT x | v XOR x |
| t+60 | 4(n−j)−2 | x | NOT v |
| t+90 | 4(n−j)−3 | NOT x | NOT (v XOR x) |
| t+120 | 4(n−j)−4 | x | v |

Each step writes NOT u and b XOR u. These identities refer to
cells of the same unmodified orbit. At tick 358 + 120n, absolute
site 2 holds the final v.

### Diagnostic change

On a second copy of the run, change only one site at tick t. For
x = v use O′+17. For x ≠ v use O′+21. Both sites carry copies of
the low operand, in opposite polarities. At the intervention the
usual digit sites still show x and v. After four additions the
register holds **x and NOT v**. This claim covers arbitrary bits
above the 43-bit class, including the suffix generated during all
earlier turns.

The changed run now gives the opposite verdict at exactly the same
deadline. When it is negative the detector stays silent forever.
The choice of diagnostic site depends on the two current digits.
The ordinary row has no intervention or external reader.

### A fixed site chosen before the inputs

The phase of one edit suffices to select any unary function of x.
Take n ≥ 2 and a turn j with j + 2 ≤ n. Choose a phase h in the
table, then flip the single site in that row on a separate copy.
Both the time and the site are independent of x, y, z and the
operation. The tick uses t = 270 + 120j.

| h | Tick | Absolute site | Final bit |
| --- | --- | --- | --- |
| 0 | t | 18 + 48(n−j) | NOT x |
| 1 | t+30 | 6 + 48(n−j) | 0 |
| 2 | t+60 | −6 + 48(n−j) | x |
| 3 | t+90 | −18 + 48(n−j) | 1 |

Each site is O′+17 in the moving coordinates at the chosen phase.
It carries NOT u. Changing that one cell to u leaves the two usual
digit sites intact. Four crossings later the pair is (u, NOT u)
regardless of the earlier high digit. The remaining additions then
produce the indicated final bit. The absolute deadline is unchanged.
This test separates the continuing influence of the literal x from
the value of the installed truth table.

### Shorter comparison payload

Without a gate argument the replay uses a second implementation of
x = y and y ≠ z, equivalent to g = 0x18.

```
0x6655 | (x << 1) | (y << 19) | (z << 11)
```

At tick 15 the sites O, O+8, O+22 and O+11 contain x, x XOR z,
y XOR z and the AND of those two comparisons. These are simultaneous
cell identities. At tick 150 the register holds x and the verdict,
so the same physical distance permits n+1 complete turns. The
[separate two-gate experiment](../reuse/README.md) tests
interventions at the individual comparison gates.

## Replay

```sh
python3 -m research compass_bell_aperture_ternary 1024 110 --gate 0x18
python3 -m research compass_bell_aperture_ternary 1024 110 --gate 0x18 --change 511
python3 -m research compass_bell_aperture_ternary 4 111 --gate 0x96 --change 2 --full
python3 -m research compass_bell_aperture_ternary 1024 110 --change 512
python3 -m research compass_bell_aperture_ternary 4 110 --gate 0x18 --project 1 0
python3 -m unittest discover -s tests -p test_compass_bell_aperture_ternary.py
lake build Rule30.CompassBellApertureProjection
```

The first run reports at tick 123239. The second changes site 24642
at tick 61590, keeps the original digit sites intact and ends in
permanent silence. The fourth run reaches the same intervention with
the shorter comparison payload. The fixed-site trial changes site
162 at tick 390 and forces NOT x, giving permanent silence. The default replay generates the
observed light cone. The full option constructs the entire patch.
The tests cover every operation on every input, and every available
turn on several operations. Negative cases check the certified
silent prefix after the last 60-tick probe.

## Lean verification

Under `Rule30.Watched.Control.Twelve.Stagger.Return` the proofs
separate the register transition from the initial payload.

* [ReturnCore](../../../Rule30/CompassBellApertureReturnCore.lean) checks
  every layer of the four-step recovery for both digits, using
  arbitrary upper continuations.
* [ReturnLane](../../../Rule30/CompassBellApertureReturnLane.lean) proves
  site values, single-cell edits, the turn invariant and the
  changed release.
* [ReturnRun](../../../Rule30/CompassBellApertureReturnRun.lean) lifts any
  certified payload to an arbitrary number of turns, including
  exact first-alarm times and silence.

Under `Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits` the
two installations specialize these theorems.

* [Return](../../../Rule30/CompassBellApertureReturn.lean) handles the
  shorter comparison, including the four early physical sites.
* [TernaryCore](../../../Rule30/CompassBellApertureTernaryCore.lean) checks
  all 2,048 table entries in the kernel. It proves the literal
  switches and register entry.
* [Ternary](../../../Rule30/CompassBellApertureTernary.lean) gives
  `Ternary.common`, `inputs`, `normal`, `alarm_iff`, `repeated`
  and `reversed` for an arbitrary Boolean function of three arguments.

* [ProjectionCore](../../../Rule30/CompassBellApertureProjectionCore.lean)
  and [Projection](../../../Rule30/CompassBellApertureProjection.lean) prove
  the input-independent switch. `Projection.fixed` and
  `Projection.outcome` accept any unary Boolean function.

The number of turns is finite and chosen at installation. The data
pair repeats every four additions, with fresh physical positions
and a decreasing unary count. An unbounded stream of new operands
and a cyclic tag halt test on an unrestricted input remain open.
