# A second sweep reads and rewrites the first sweep's outputs

A finite row of independent bits can be updated twice, with two
independent masks, on one Rule 30 orbit. **Each second write uses
the first write on its original ray.** Across the whole array, every
changed and every preserved bit survives until the second sweep.
A third sweep uses the second outputs and restores the original data.
The three sweeps repeat indefinitely.

For input $D$ and masks $A,B$, the three successive results are

$$
D\oplus A,\qquad D\oplus A\oplus B,\qquad D.
$$

The ordinary calculation has no external edits. A diagnostic can
replace **the entire first output vector at once** with arbitrary
$U$. The second sweep then returns $U\oplus B$. Replacing the second
controls by arbitrary $C$ as well gives $U\oplus C$. In particular
the second operation uses the persisted first write even if the
old input is held fixed.

## An example with two banks

Use the compact layout and group the four storage cells in pairs.
In each pair, the first mask chooses one cell and the second mask
chooses the other. Each mask can choose either cell independently.

```sh
python -m research nand_sweeps 1010 1001 0110
python -m research nand_sweeps 1010 1001 0110 --replace 0101 --controls 1100
python -m unittest discover -s tests -p 'test_nand_sweeps.py'
lake build Rule30.NandLifetime
```

| Data | First mask | First output | Second mask | Second output | Third output |
| --- | --- | --- | --- | --- | --- |
| 10 | 10 | 00 | 01 | 01 | 10 |
| 10 | 01 | 11 | 10 | 01 | 10 |

The diagnostic computes $0101\oplus1100=1001$ on the second sweep.
The replay evaluates literal cells in the compact layout and uses
the proved return of a right suffix to skip the long waits. For
the changes it evaluates the local comparisons separately for each
cell. The simultaneous array, its gaps and the joint intervention
are covered by Lean. Their spacing is too large for a direct replay.

## Three operations on one storage ray

Each instruction of the [preloaded NAND stream](../nand_pair/README.md)
receives a selector $x$ and two independently supplied bits $y,z$.
Use $L=-466i-251$ for storage at instruction $i$. At tick $t$, ray
$L$ is physical site $L+t$. Let $R=L+27$. The second and third
operations use the same storage ray $L$ again.

| Sweep | Relative tick | Ray | Physical reading |
| --- | --- | --- | --- |
| First | 37 | $L+196$ | NOR answer $x$ |
| First | 155 | $L$ | $y$ |
| First | 160 | $L$ | $F=y\oplus\neg x$ |
| First | 160 | $R$ | $Q=z\oplus x$ |
| Second | 160 | $L$ | $F$ |
| Second | 174 | $L,L+3$ | $\neg F,\neg z$ |
| Second | 179 | $L$ | $G=F\oplus\neg z$ |
| Third | 179 | $L,L+1,L+2$ | $G,Q,x\land\neg z$ |
| Third | 180 | $L$ | $G\oplus Q=y$ |

The first two new commands, at $L$ and $R$, are both read by
NOR gates at relative tick 160. The third operation takes one
Rule 30 tick. The OR of $Q$ and $x\land\neg z$ is $Q$.

The two data bits and the incoming selector need no relation.
To make $x$ independently programmable for each storage cell,
start with register 1 and allocate three packets per cell. Supply
the successive pairs $(A,0),(D,\neg B),(0,0)$. The first
packet makes $x=\neg A$, the middle packet is the designated
storage cell, and the last restores the register to 1. Each
storage cell costs 1,398 sites in the compact layout. The fixed
left background repeats the 10 packet and the right tail is blank.

## The clock

All reported times are ordinary Rule 30 ticks. In cycle $n$ visit
every instruction $i\le n$. Use

$$
P(n)=2^{255+466n},\qquad S(n)=312(n+1)P(n).
$$

Number the three sweeps $h=0,1,2$. For instruction $i$ add the
relative tick in the table to

$$
(3n+h)S(n)+312i.
$$

Every sweep finishes before the next begins. The next cycle adds
one more instruction. A suffix return of period dividing $P(n)$
aligns the relevant phases. No reseeding occurs. Cells away from the
specified read times continue to evolve throughout the wait.

The compact setup reads the addresses one after another. To put
all addressed bits in **one row**, use the sparse layout instead.
Define

$$
K(0)=0,\quad J(i)=3K(i)+1,\quad
K(i+1)=K(i)+P(J(i)).
$$

Use slot $K(i)$ of the three-packet layout for logical cell $i$.
The seed for $m+1$ cells has $K(m)+1$ slots. For $n\ge m$ use
instruction $J(n)$ and cycle $J(n)$ in the clock formula.
At those ticks every earlier $J(i)$ is also at its own required
phase. All addressed data and controls consequently appear on
common rows. There are five ticks between the first preload and
the first output, 19 ticks between the second input and the second
output, and one tick between the third input and the third output.

## Testing the physical dependencies

* At the first NOR output, change the selector alone. Both preloads
  stay unchanged and the opposite command toggles.
* Replace a first write at $L$ by $u$. The second sweep sees $u$
  and at relative tick 174 the storage ray contains $\neg u$.
  Independently set the donor at $L+3$ to $c$. Five ticks later
  the same storage ray contains $u\oplus c$.
* In the sparse layout the previous test works simultaneously
  at all initialized addresses. With the first replacement alone,
  the first, second and third outputs at every subsequent cycle are
  $U$, $U\oplus B$ and $U\oplus A$. No further interventions
  are made in this test.
* For $x=z=0$, change the two first outputs at $L,R$ to arbitrary
  $u,v$. The third sweep sees $\neg u,v,0$ on rays $L,L+1,L+2$.
  One tick later $L$ holds $\neg u\oplus v$. A change to $R$ alone
  preserves the next register and the unread program. This last
  two-ray guarantee uses the indicated low-selector case.

The one-site comparison follows from the update on right-moving
rays. The difference at the rightmost changed site persists. For
a whole vector the proof uses disjoint light cones for the short
operations and the dyadic return theorem for the intervening
waits. Thus a replacement in one addressed cell does not spoil
the other addressed reads on these clocks.

## Limits

The masks are determined by the initial packets. The third sweep
restores the data after two independently controlled writes. Only
the left ray of each designated packet is used as the repeated
storage bit. The array can hold any finite number of independent
bits, with huge spacing for simultaneous reads. Increasing the
clock's prefix does not create arbitrary fresh payloads. A program
that updates its masks using the new array data, then continues
growing without a prescribed reset, remains open.

## Lean proofs

All results are in `Rule30.NandPair.Sweep` or its subnamespaces.

| File | Main results |
| --- | --- |
| [NandReplay](../../../Rule30/NandReplay.lean) | Exact 11-cell context for the second control and the third update |
| [NandSweeps](../../../Rule30/NandSweeps.lean) | `visit`, `cycle`, `separated`, `expanded` |
| [NandPersistence](../../../Rule30/NandPersistence.lean) | `reuse`, `crossed`, `indefinite` |
| [NandCapacity](../../../Rule30/NandCapacity.lean) | `finite_patch`, `capacity`, `banks` |
| [NandControl](../../../Rule30/NandControl.lean) | `gate`, `first_test`, `copy_test` |
| [NandRelay](../../../Rule30/NandRelay.lean) | `Relay.continue_right`, `Relay.repeated` |
| [NandTogether](../../../Rule30/NandTogether.lean) | `Array.visit`, `Array.vectors` |
| [NandVectors](../../../Rule30/NandVectors.lean) | `Array.all_changes` |
| [NandLifetime](../../../Rule30/NandLifetime.lean) | `Array.forever` |
