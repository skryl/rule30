# Addition followed by two physical decisions

A finite patch between identical alternating exteriors adds two
independently encoded nonnegative integers. The first two bits of
the sum control successive repairs on the same Rule 30 orbit. Three
cells at a later repair identify the low three bits. The higher part of
the sum is still present in a moving register of arbitrary chosen
width.

No detector, external counter or intervention selects a repair.
The decoder for the arithmetic result does use the width and the
location of the collision. Restoring the local stripe does not
restore the input layout. A second autonomous addition on the
remaining register is open.

## One orbit

Let w ≥ 3 be the precision. Write A in the phase code of the
[westbound counter](../../../Rule30/Counter.lean). The second operand
B is unary. It places the start of that unchanged register at
P = 2B + 3 + (B mod 2). Site one holds B mod 2 and sites two
through P − 1 are zero. Use the alternating background, high at
even sites, through site zero. End the finite register with a
single defect and resume that same background.

The first high at site t + 4 occurs at tick B. This is the
collision. The register has advanced through B phases, adding B.
Let H = B + (B mod 2). Site numbers below are relative to H.

1. At contact, sites 1–6 read `00110s` with s the parity of A+B.
   Sites 1–2 first return to `01` four ticks later for s = 0 and
   eight ticks later for s = 1. At four ticks the distance between
   the first and last defects has increased by four exactly on the
   odd branch.
2. At that first repair the next sites 3–7 read `1100q`. The
   physical cell q is the complement of the second binary digit
   of A+B. Sites 3–4 first return to `01` after another five ticks
   if q = 0 and nine if q = 1.
3. The first restoration of all eight pairs from site 1 through
   16 distinguishes the eight low residues. Each of these delays
   is measured from contact. Three raw cells at sites 18, 29 and
   34 in this row identify the same residue without a timer.

| (A+B) mod 8 | First repair | q | Next repair, additional ticks | Eight pairs | Three cells |
|---:|---:|---:|---:|---:|:---:|
| 0 | 4 | 1 | 9 | 36 | 111 |
| 1 | 8 | 1 | 9 | 53 | 101 |
| 2 | 4 | 0 | 5 | 40 | 000 |
| 3 | 8 | 0 | 5 | 38 | 010 |
| 4 | 4 | 1 | 9 | 39 | 110 |
| 5 | 8 | 1 | 9 | 44 | 001 |
| 6 | 4 | 0 | 5 | 35 | 011 |
| 7 | 8 | 0 | 5 | 45 | 100 |

The [single-cell switch](../../../Rule30/CouplerStripeAbacusSwitch.lean)
works for **every continuation** after q. The intact stripe and
`1100` suffice. One tick produces `001q`. If q = 1 the next cell
is also high. The two cases enter the four- and eight-tick
[repair routines](../../../Rule30/CouplerStripeDuplexDelay.lean).
Adding two to the input register at fixed B leaves the contact and
first repair times unchanged, flips q, and changes the next repair.
This comparison uses two ordinary initial conditions.

## What survives

The loader takes counter phase E+A, with
E = 192 + 8 × Counter.start(w). It retains indices zero through
L = max(112, tap(w−1)). The first 113 sites of the single-seed
register already repeat every eight ticks from 192 onward. All
taps of index 3 and above lie beyond those sites.

At elapsed time d from contact, the register cell j occupies
site 3 − d + j relative to H. For 0 ≤ d ≤ 53 the whole interval
104 ≤ j ≤ L still agrees with the free register at phase
E+A+B+d. This includes every higher tap. The three-cell tag
chooses the correct offset d and fixes the first three counter
taps at that phase. Inverting the counter code with reference
E+d recovers (A+B) mod 2^w. For a sum below 2^w this gives the
exact integer. The [separation theorem](../../../Rule30/CouplerStripeAbacusDecode.lean)
shows that different non-overflowing quotients with equal low
residue must differ at a higher physical tap.

The high interval continues unperturbed during these repairs.
These claims give a decodable register and actual control over two
physical transitions. They do not prove that the branch rewrites
the retained interval or that another instruction can already use
the entire output. The startup cost and tap spacings grow quickly
with precision.

## Verification

[Field](../../../Rule30/CouplerStripeAbacusField.lean),
[Cycle](../../../Rule30/CouplerStripeAbacusCycle.lean) and
[Encounter](../../../Rule30/CouplerStripeAbacusEncounter.lean)
prove the layout, phase recurrence and first contact.
[Packet](../../../Rule30/CouplerStripeAbacusPacket.lean) connects
the finite collision calculation to actual cells. The kernel checks
the eight cases in [Table](../../../Rule30/CouplerStripeAbacusTable.lean).
[Repair](../../../Rule30/CouplerStripeAbacusRepair.lean) and
[Return](../../../Rule30/CouplerStripeAbacusReturn.lean) lift them to
the two decisions and eight-pair restoration.
[Register](../../../Rule30/CouplerStripeAbacusRegister.lean) proves
preservation. [Result](../../../Rule30/CouplerStripeAbacusResult.lean)
combines these on one finite perturbation and proves the two-input
comparison.

```sh
lake build Rule30.CouplerStripeAbacusResult
python3 -m unittest tests.python.coupler.test_coupler_stripe_abacus
python3 -m research.coupler.stripe_abacus.coupler_stripe_abacus 257
```

The [replay](coupler_stripe_abacus.py) covers three- and four-bit
registers. It generates the initial single-seed phases, locates the
repairs from raw rows and decodes the restored row separately.
AVX-512 replay passed for all 16 register values at B = 257.
The tests also check all 128 possible switch inputs through the
nine-tick causal boundary. The arbitrary-width result is in Lean.
