# Pulse-driven registers and carries

These constructions use actual Rule 30 cells. Ray `r` is at site `t−r`
on row `t`. Except where a finite source is specified, the right half
starts at site 1 with the repeating period `11111000101110101000`, and
the left half has a finite patch on zero stock. This supplies the 12-tick
trit word `Q=200212201220` forever at the cut. A trit of 2 means the
nearest eastern bit is high. Otherwise the trit is the next eastern bit.

## Two stages of arithmetic

Place four independently chosen bits at rays 8, 9, 13 and 15, in that
order, over a 17-cell patch with constant part `0x40f2` read low bit
first. All other rays ≥17 can hold arbitrary data. Let `a,b,c,d` be the
four bits. At every `t=56+3072l` read the following ordinary cells.

| Ray | Value |
| --- | --- |
| 13 | S, parity of a,b,c |
| 14 | C, majority of a,b,c |
| 15 | d XOR (a AND b AND c) |
| 16 | H, d XOR C |

On the very next tick ray 16 becomes `K = d AND C`. Consequently
`S+2H+4K=a+b+c+2d`. The second stage uses the generated carry.
Rule 30 forms H XOR (ray 14 OR ray 15). Whenever ray 15 disagrees with
d, C is already high and masks that disagreement.

The ordinary result and the causal check are separate theorems. Forcing
the carry to its opposite at tick t changes ray 16 at t+1 precisely when
`d=(a AND b AND c)`. The intervention is absent from the arithmetic run.

There is also a 10-cell unsigned adder. Put a,b,c at 0,2,5, with all
other cells of this block zero. At ticks `24+192l`, rays 8 and 9 are C
and S. Ray 10 changes on the next tick iff any of a,b,c is high.

A five-cell register on rays 7,10,11,12,13 has a different layout, all
other cells through 13 initially zero. The same layout returns every
24 ticks with data updated. For input (a,t,b,c,d), the new values are

```
7    NOT a
10   t XOR a
11   a XOR t XOR (NOT b)
12   c XOR (a AND b)
13   d XOR majority(a,t,NOT b) XOR (c AND a AND NOT t)
```

The first four cells repeat after four updates. These are autonomous
repetitions, with no arbitrary new command stream imposed during a run.

## Scalable clocks

Let Z(j) be the western tape produced from blank stock by j complete
periods of a fixed trit clock whose first trit is 2. This includes Q
and the 48-tick T from [the digit receiver](TWENTY_THREE_CRYSTAL_DIGIT.md).
The front advances exactly two cells per tick. For every k define
`u(k)` as the first set bit of Z(2^k). It exists within
`2·period·2^k` cells. At every phase j, adding `2^k` pulses preserves
every earlier position and complements the bit at u(k).

This follows from the triangular update on the tape. A cell is XORed
with a function of cells strictly to its east. Thus the first difference
between two tapes survives every common input. Doubling the elapsed
period must restore at least one additional cell.

The first k such pins encode a residue modulo `2^k` exactly. The coding
can depend on lower bits. A separate initial phase r on the western
stock and j incoming pulses produce the code of r+j. For any live Q or
T countdown these statements hold at each prefix through its last
complete pulse, with arbitrary continuation past the installed register.

## From phase to a raw selector

Write `d=2^k`, `u=u(k)`, `v=u(k+1)`. The bit change on v over d pulses
from initial phase r has the opposite value at phase r+d. Choose the
initial cells below v from phase 0 or d so this change is the operand a.
Set the single cell at v to b. Every d pulses the pair becomes
`(!a,b XOR a)` and the entire prefix through v re-enters the same
encoding. This increments `2b+a` modulo four. The choice of a uses a
phase word. The incoming pulse count is a separate operand.

To use only a single site for a as well, walk between the two initial
phase words, replacing one cell at a time. The first replacement that
changes the bit obtained at v selects a site in `[u,v)`. The target
and that selector are independent initial cells. At the end of d pulses
the target contains b XOR the selector, up to a known selector polarity.
The register prefix repeats after `2^(k+v+1−u)` pulses. This bound
allows for all free cells in the gap.

## Nonlinear gates and greater depth

Keep the two-site selector, set b low, and place independent literals
at v+1 and v+2. The second literal is an XOR target. The mixed Boolean
difference of the target in the selector and first literal changes
between ticks `12d` and `12d+1`. At one of these two dates the target
therefore implements a signed Toffoli update. The date and signs are
fixed by the template. They do not depend on the assignment. For k=1
all three signs are positive and tick 24 gives exactly `c XOR (a AND b)`.
The operation repeats with period dividing four times the two-site
return bound.

A further cell at distance one beyond an output can hold a new independent
literal. At the next ray the full mixed coefficient obeys

```
C(n+1,t+1) XOR C(n+1,t) = C(n,t)
```

Here C(n,t) is the XOR over all assignments to the n inputs, hence
the coefficient of their full product in algebraic normal form. The
identity follows because the new literal reaches its own ray by XOR,
and the next cell sees an OR of that ray with the preceding output.
After m extensions one physical bit has full degree m+2 at a common
date between the gate date and m ticks later. Each extension costs two
rays. This is a statement about degree. Lower-order terms remain.

For propagation at the maximal speed a more precise result holds.
Start a variable at ray r, insert guards at r+1,r+3,…,r+2m−1 and
use zero fillers in between. At tick m, ray r+2m depends on the initial
variable iff all guards are low. Indeed, as long as every previous
guard was low the next guard is still its original value. The full
output can contain a nonlinear function of the guards independent of
the variable. Reading sensitivity alone would require comparing runs.

## Proofs and replay

The Lean module prefix is
`Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDial`.

* `Bits`, `Read`, `Control`, `Advance`, `Board` cover the clocks, both
  operands, re-entry and the finite count source.
* `Wire`, `WirePair`, `WireLoop`, `Wind` cover single-site controls and
  the common periodic exterior.
* `Third`, `ThirdGate`, `ThirdRun`, `ThirdWind` prove the nonlinear gate.
* `Guard` and `Degree{,Rise,Chain}` prove fastest-path sensitivity and
  arbitrary mixed degree on ordinary Rule 30 rows.
* `Add`, `AddPlain`, `AddChain`, `AddOutput` prove the arithmetic.
  In particular `Adder.Chain.total` is the numerical identity and
  `Adder.Chain.change` is the intervention test.

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal_dial 2
python -m unittest discover -s tests/python/bobbin -p '*crystal_dial.py'
```

The replay computes the layout using low-order bit operations and checks
the reported cells on the ordinary simulator, using AVX acceleration
when available. Future work needs repeatable coupling to independently
generated commands. These periodic registers and degree results do not
establish universality or an intrinsic unscheduled halt alarm.
