# Reusing a written cell in an unbounded chain

At tick 12 of the [conditional switch](../switch_chain/README.md), one stored
cell has just been written twice. Every 256 ticks from then on,
**that cell and two others form a three-bit counter**. All three
sites can be loaded independently. Its nonlinear output is the
literal first input to another nonlinear update, then another, with
no bound on the number of updates.

The three sites are fixed in the frame moving right one site per
tick. In this frame ray j at tick t means physical site j + t.
Write H for a one-tick update in this frame.

```text
H(r)[j] = r[j] XOR (r[j+1] OR r[j+2])
```

## Run the experiment

```sh
python3 -m research dyadic_chain --feedback
python3 -m research dyadic_chain --launch 0
python3 -m research dyadic_chain 110110 --initial 1
python3 -m research dyadic_chain 110110 --initial 1 --raw
```

The row has all idle switch records and input one. Its left tail
is a fixed 76-cell periodic word and positive sites are zero.
`--feedback` inspects the same three rays and a fourth controller.
The next command follows a chain of three gates from tick 12 on this
row. The last two commands choose when to start watching the same
orbit. Each digit pair specifies a second operand and old target.
By default the operands use the polarity convention below.
`--raw` specifies the actual physical bits. The simulator advances
a finite prefix which includes every site affecting the observations.

## One register with independent physical inputs

At times 12 + 256m read A, B, C on rays −18, −20, −21. The next
three bits, on exactly those rays, obey

```text
A' = NOT A
B' = B XOR (NOT A)
C' = C XOR ((NOT A) AND B)
```

The input 111 visits 011, 100, 000, 110, 010, 101 and 001, then
returns to 111. The update also holds if any or all of these bits
are replaced at a return, leaving every other site alone. To check
this directly, pack the 22 sites −21 through 0 with −21 in the low
bit. The word at tick 12 is `0x2eaeab`. Substitute any word
`0x2eaea0 + 8*A + 2*B + C` and apply H 256 times. The fixed bits
return exactly and the three changed bits follow the table.

There is a second way to control A that uses no intervention during
the computation. Change the first preloaded switch record from
`1001` to `1011`, changing only the datum d among the instruction
fields. At tick 12 the entire two configurations differ at one
physical cell, site −6, where A = NOT d. This choice controls all
later switch addresses and makes C at tick 268 equal NOT d.
At that time C is physical site 247. This comparison concerns the
first return. The arbitrary length chain below uses the unchanged
reference orbit.

## A second read of the controller

The same trajectory also returns to the original switch rays with
**all four** combinations of two stored data d and e. For any k ≥ 0,
start at tick 2048k + 256d with d in {0, 1}. Here e is one exactly
when k is even.

| Relative tick | Ray | Value |
|---|---|---|
| 0 | −18 | d |
| 11 | −18, −17, −16 | d, 1, 0 |
| 11 | −24 | e |
| 12 | −18 | NOT d |
| 16 | −24 | E = e XOR d |

Let D be 256 for d = 0 and 2048 for d = 1. At relative tick D + 11
the old datum on −24 is E. At D + 16 this same cell reads NOT E.
The proof also replaces E alone at tick 16 with either u, obtaining
u and NOT u at these two later observations. These are read times.
The bit may change between reads.

## The chain

For the default experiment put T = 256, t₀ = 12. For `--short` put
T = 16, t₀ = 0. Define Rᵢ as the greatest ray where the row at t₀
and the row at t₀ + T·2ⁱ differ. These rays exist for every i and
move strictly left. The first seven default rays are −18, −20, −21,
−24, −27, −28, −31.

Choose any launch m ≥ 0. Gate i starts at tick
t₀ + T·(m + (4ⁱ − 1)/3) and lasts T·4ⁱ ticks. It reads x, b, z
on rays R₂ᵢ, R₂ᵢ₊₁, R₂ᵢ₊₂. The value written on R₂ᵢ₊₂ at the end
is exactly the next x, at the same ray and tick.

```text
x_next = z XOR γ XOR ((x XOR α) AND (b XOR β))
```

The polarities α, β, γ depend on i and m modulo 4ⁱ. Hold this
residue fixed and vary the next three launch bits. All eight input
triples occur exactly once with the same polarities. Four samples
determine the table for the change to z.

* For any n, the initial x and the n raw pairs (b, z) occur in every
  possible combination exactly once in 2^(2n + 1) consecutive launches.
* One can instead request pairs y = b XOR β and
  d = z XOR γ XOR (α AND y). These enjoy the same bijection and give
  **x_next = d XOR (x AND y)** without changing the output bit.
  The polarities can be computed from the first 2i scheduled bits
  before the three inputs to this gate are specified.
* At any link, keep all higher rays through the first two operands
  fixed. The old target and the two fresh operands of the next gate
  can be chosen in all eight combinations. Flipping the old target
  changes the following gate’s result exactly when its second
  adjusted operand is one.

The number of launches grows exponentially. The script stores the
whole phase table for a requested length. Small examples run quickly.

## Why the computation continues

If two rows first differ at j when read from the right, the rightmost
difference remains at j under H. At Rᵢ the time offset T·2ⁱ thus
always flips that bit while leaving all higher rays unchanged. Applying
this twice restores Rᵢ as well. The left periodic stock rotates by
49 positions every tick. None of the time offsets T·2ⁱ can restore
its phase, because they lack the factor 19. Hence another difference
always exists farther left. This also works with any finite switch
program before the common stock.

Consequently the first n observed bits run through every n-bit word
once in 2ⁿ visits, even when each has its own fixed observation delay.
On the closure of the orbit in the topology of agreement on right
tails, the infinite list of raw bits determines the whole row. Each
bit is updated by XOR with a trigger depending only on previous bits
in the list. Across one complete list of i-bit inputs, the XOR of
trigger i is one, by telescoping to the guaranteed flip after 2ⁱ
visits. The trigger has Boolean degree i and depends essentially on
every earlier bit. Applying the same argument to a subsampled orbit
of stride T·4ⁱ gives the three-input law used at gate i.

## Checked results and scope

The entry import is [DyadicLink](../../../Rule30/DyadicLink.lean) and the
namespace is `Rule30.Dyadic`.

* [DyadicStock](../../../Rule30/DyadicStock.lean) gives the infinite sequence
  of rays and proves that the switch computation continues too.
  [DyadicFactor](../../../Rule30/DyadicFactor.lean) and
  [DyadicDegree](../../../Rule30/DyadicDegree.lean) establish the orbit
  coding and full Boolean degree.
* [DyadicChain](../../../Rule30/DyadicChain.lean),
  [DyadicFork](../../../Rule30/DyadicFork.lean) and
  [DyadicProgram](../../../Rule30/DyadicProgram.lean) prove the raw and
  adjusted instruction laws and the conditional use of a prior result.
* [DyadicPatch](../../../Rule30/DyadicPatch.lean) permits a finite seed with
  blanks on both sides for any requested finite experiment. The last
  target can then be changed at a single physical site.
  [DyadicRuns](../../../Rule30/DyadicRuns.lean) also retains the original
  periodic left tail by using multiples of 19 as launch numbers for
  the short chain.
* [DyadicCore](../../../Rule30/DyadicCore.lean),
  [DyadicFeedback](../../../Rule30/DyadicFeedback.lean) and
  [DyadicLink](../../../Rule30/DyadicLink.lean) establish the literal
  three-cell counter, the returning switch and their shared data.

The infinite orbit has the dynamics of a dyadic adding machine.
Choosing a launch selects an existing computation. At deeper
gates, intervening cells can vary with the selected phase. Only
the first register has the three-site substitution guarantee here.
These facts leave open how a computation can select its own later
instructions and support a universal simulation.
