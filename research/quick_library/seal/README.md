# A switch can retain a write or discard it

Two inputs determine whether a change made at tick 6 survives the
next return. The same three cells then work again. When the change
survives, its new value selects a second write. Both switches reload
their selected results on subsequent visits.

The same periodic background has an unbounded version. Start with
**any nonempty finite change** to it. Arbitrarily far out on that
one trajectory, three adjacent cells keep choosing between two
records. They reload the selected bit, change the other record and
combine the two successive writes. A separate encoding supplies any
three input bits and a single additional cell governing retention.

[First switch](../../../Rule30/QuickLibrarySealCard.lean) ·
[Second switch](../../../Rule30/QuickLibrarySealCardRelay.lean) ·
[Unbounded bank](../../../Rule30/QuickLibrarySealBank.lean) ·
[Replay](quick_library_seal.py)

## Four changing records and two literal controls

Repeat **100000011** from positions divisible by nine on both sides.
Rays move one site right each tick, so ray j reads site j + t at
tick t. Start the records A,B,C,D on rays 0,−1,−2,−3. Write the
following word on rays 1 through 16, low bit first.

    0x86fc + 4096 I + 16384 J

The only variable sites in this word are 13 and 15, holding I and J.
Every 4,608 ticks these sixteen cells and all higher rays return.
Let Q = NOT I AND J. Use the following operation F on any triple.

    F(A,B,C) = (NOT A, B XOR NOT A, C XOR A)

Address A selects B for zero or C for one. F toggles just the chosen
record and switches the address. With each time measured from the
start of the current round, call the provisional output (H,U,V).

| Tick | Rays | Value |
| ---: | --- | --- |
| 6 | 0,−1,−2 | (H,U,V) = F(A,B,C) |
| 9 | −2 | NOT (V XOR (H AND U)) |
| 12 | −2 | U XOR V XOR I |
| 12 | 2 | Q |
| 14 | −1 | U XOR Q |
| 28 | 0 | A XOR Q |
| 95 | 1 | Q |
| 4,608 | 0,−1,−2 | (H,U,V) when Q is one, original (A,B,C) otherwise |
| 4,608 | −3 | D XOR (Q AND (NOT A OR (B = C))) |

A separate comparison at tick 95 reverses only the cell holding Q
on ray 1. This reverses the address at tick 4,608 on all 64 inputs.
The comparison can disrupt later commands. In the ordinary program
the recurrence holds forever. In particular, when Q is high and A
is low, the first write to B survives. At the following issue D
changes exactly when that B differs from the freshly written C.

## Another selection on the same orbit

With Q high, follow rounds beginning at A = 0. Each such round comes
back 9,216 ticks later. Ray −1 is now the second address. Its value
at tick 43 is the B written at tick 6.

| Tick | Triple on rays −1,−2,−3 |
| ---: | --- |
| 43 | X,Y,Z = NOT B, C, D XOR (B AND NOT C) |
| 109 | X₁,Y₁,Z₁ = F(X,Y,Z) |
| 179 | X₁,Y₁,Z₁ XOR Y₁ |
| 222 | X₁,Y₁,Z₁ XOR (X₁ AND Y₁) |
| 9,259 | NOT X, NOT Y, NOT Z |

All eight X,Y,Z assignments are possible. On the next visit the
record selected at 109 already holds its written value. The next
write goes to the other record, preserving the earlier result.
Reversing only the B output at tick 6 reverses the address at 43,
leaves the C input there intact, and reverses the C outcome at 109.

For example, start with ABCD = 0000 and IJ = 01. The first four
4,608-tick boundaries give 1101, 0111, 1010 and 0000. The second
switch sees 100 and writes 001. Its next load is 011. This has
kept the new one on ray −3 and now addresses ray −2.

## What repeats at arbitrary depth

The physical rule on moving rays is

    G(x)[j] = x[j] XOR (x[j+1] OR x[j+2]).

The period-nine background returns after 72 ticks of G. Write
P = 72 × 2ⁿ. For every nonempty finite perturbation the original row
and its image under P ticks have a rightmost difference r. All rays
above r return after P ticks, at every phase. Ray r inverts. As n
increases these positions strictly decrease.

A short [local implication](../../../Rule30/QuickLibrarySealBarrier.lean)
ensures this sequence never ends. If two adjacent rays agree with
the background from ticks 0 through 7, the ray immediately higher
agrees at tick 2. This works at every phase. The kernel checks 72
phases and all 16,384 assignments to the fourteen unknown cells.
Starting from a disturbance that persists on its highest ray, the
contrapositive forces a difference at least k rays farther down
within 7k ticks. A finite perturbation cannot return globally under
any positive multiple of 72.

For a patch between l and h, inclusive, the bounded search for r uses

    l − 2P ≤ r ≤ h − n.

Take n ≥ 3 with h − n + 810 < l. At the three rays r,r−1,r−2
there are four fixed sampling times within each period. The first
is at most 402 ticks from the start. They repeat at the same offsets
forever. Starting with the load (A,B,C), the next three observations
are exactly

    (H,U,V) = F(A,B,C)
    (H,U,V XOR U)
    (H,U,V XOR (H AND U)).

The next load follows one of three laws, fixed at this station.

| Mode | Next load | Next level's address ray |
| --- | --- | --- |
| First | H,U,V | r−1 |
| Second | H,NOT B,V | r−2 |
| Both | H,NOT B,NOT C | below r−2 |

All three reload the selected write and alternate the address.
The unselected bit can change before the next load. If p and q are
two consecutive selected results, the last two observations of the
second visit give p XOR q and q XOR (H AND p). The next lower ray
at the tick after the second write changes by p OR q. In the
[single-cell comparison](../../../Rule30/QuickLibrarySealEdit.lean), changing
only a written record reverses every subsequent XOR at this station.

In the first two modes, every other visit writes the exact ray used
as address at the next level. Index these writes by j starting at
zero. The [transfer proof](../../../Rule30/QuickLibrarySealRoute.lean) gives
a fixed offset of one or two such that visit j plus that offset on
the next level reads the raw value written on visit j. Reversing the
write alone reverses this later address. The third mode lacks this
particular connection.

## How the observation times are chosen

Over an even delay the three-bit return is affine. With its first
bit inverted only [five coefficients](../../../Rule30/QuickLibrarySealAffine.lean)
remain. While the periodic background still supplies the two rays
above the triple, a [32-row table](../../../Rule30/QuickLibrarySealProgram.lean)
gives four offsets for each possible return. The kernel checks them
on all eight triples. The upper rays then repeat the same drive at
each visit, whatever the three initial bits or any lower data.

For a separate controlled experiment change just site 0 of the
background and take any n ≥ 811. Choose the corresponding r and
prepare all three desired inputs backwards. Removing just that
higher perturbation leaves the first four observations unchanged.
At the next load the selected write is **discarded**. On this
disabled branch all n raw cells from r down to r−n+1 return every
P ticks at every phase, with arbitrary data. On either branch two
different payloads in that window stay distinct there at all times.
The same pair of periodic exteriors works for all finite payloads.

## Checks and limits

    lake build Rule30.QuickLibrarySealCardRelay
    make orbit_fast
    python3 -m research quick_library_seal 0000 --commands 01 --diagnostic
    python3 -m research quick_library_seal 0000 --commands 11
    python3 -m research quick_library_seal --check
    python3 -m unittest discover -s tests -p test_quick_library_seal.py

The replay checks all 64 inputs to the 4,608-tick circuit. It also
checks three smaller examples of the general laws using separately
searched offsets. One initial change at site 1 gives a switch on
ray −18 at period 9,216 and another on ray −20 at period 18,432.
The write on ray −20 at 12,665 becomes its address at 19,992.
These smaller examples are finite checks. The infinite claims above
use the Lean proofs. The 4,608-tick circuit itself is a finite patch,
so the unbounded bank theorem applies to its whole trajectory too.

All sampling schedules describe events on ordinary orbits. They
supply no commands to Rule 30. Each three-bit return has order at
most four. No argument here guarantees that adjacent transfers
continue indefinitely, that arbitrary stored records can direct a
return path, or that a stationary observation recognizes unrestricted
halting.
