# A conditional write that controls the next read

One bit selects which of two stored cells to complement. The new high
bit then chooses between the new low bit and a third cell. The low bit
is rewritten on its original moving ray. The selected value enters a
different stored bit, which goes on to select the next write.

**Changing one preloaded operand has two possible effects.** If the
computed selector skips it, no subsequent controller changes. If the
selector takes it, every subsequent address and second write changes
through an arbitrarily long sequence of the carry instructions below.
Both outcomes are proved for ordinary Rule 30 orbits. The comparison
needs no intervention during either run.

## A two-record test

```sh
python3 -m research switch_chain 1001 1001 --initial 1
python3 -m research switch_chain 1001 1011 --initial 1
python3 -m research switch_chain 1001 1001 --initial 0
python3 -m research switch_chain 1001 1011 --initial 0
```

Only the old low datum of the second record differs between each pair
of programs. With input one the second selector is one, so the changed
datum is read. **The two entire configurations differ at exactly one
site at tick 27 and still exactly one at tick 28.** These sites are
−15 and −14 on the same ray. The controller at site −16 at tick 32
is one in the first run and zero in the second. This difference changes
every later write address. With input zero the selector skips the datum
and all later controllers and write addresses match.

## What to inspect

Let the ray coordinate be physical site minus tick. Stage k starts
at tick 16k on ray j = −24k, at physical site −8k. Each four-digit
instruction `fcde` includes independent old bits c, d, e. Digit f
is 0, 1, 2 or 3 for zero, NOT x, x or one respectively. The tape
builder uses these literal records alone. The initial controller x
occupies site zero.

| Tick from start | Ray | Value |
|---|---|---|
| 0 | j | incoming x |
| 0 | j − 18 and j − 17 | old low d and old high c |
| 11 | j − 18 | A = d XOR (NOT x) |
| 11 | j − 17 | B = c XOR x |
| 11 | j − 16 | Z = f(x) |
| 11 | j − 24 | old e |
| 12 | j − 18 | U = A XOR (B OR Z) |
| 16 | j − 24 | E = e XOR (if B then A else Z) |

The first pair update always complements exactly one of d and c. The
second low value U and the controller E each reuse data written at
tick 11. E is already the next x. Both the time and the position of
every sample are fixed independently of the data.

Two useful special cases follow from the same table.

* With f = 1 the second write is **U = d XOR (x AND NOT c)**.
  The old d, first result A and nonlinear update U share one ray.
* With f = 2 the controller is **E = e XOR (if d then x else c)**.
  The internal selector B was itself computed in the first update.

## Does the read really depend on the selected cell?

```sh
python3 -m research switch_chain 3000 3110 3001 3111 --replace 0 1 0 0
python3 -m research switch_chain 3000 3110 3001 3111 --replace 0 1 1 0
python3 -m research switch_chain 3000 3110 3001 3111 --post 0 0 --check
```

The first two comparisons set A, B and Z just after the initial
conditional write. Only B differs between them. The same law holds
for every independent triple, every e, and every following program.
All triples also occur in ordinary runs. Every later record is still
available with its old data.

The final comparison changes only the second low result U. For any
nonzero triple, substituting u in that cell changes E by U XOR u.
The all-zero triple is excluded from this last guarantee. The first
write and the selection rule hold on all eight triples.

A **carry instruction** has d = c and f(c) = 1. In particular `3000`,
`3001`, `3110` and `3111` permit independent choices of c and e at
each step. Every carry instruction satisfies

```text
A = NOT B
U = B
E = U XOR (NOT e)
```

Changing U alone to u makes E equal u XOR (NOT e). All later
selectors and second writes differ by exactly U XOR u through any
carry suffix. For the preloaded comparison, the difference transmitted
through the suffix is B AND (old d XOR new d). These are two distinct
checks, one changing an intermediate state and one changing the program
before it begins.

## One row and repeated use of the same rays

The writer takes 11 ticks and 18 rays. The read takes another 5 ticks
and 6 rays. A finite check covers every possible continuation above
each block. In both blocks the maximal dependency cone extends only
four sites beyond the block width. A separate check proves that the
unread program below the block is unaffected by arbitrary input-side
changes. The actual left extension uses triangular inversion. Each
missing bit enters its later value by XOR with a function of the
higher bits already filled in.

For any finite list of N records the remaining instructions can all
be `1001`, an identity on the controller. The proof gives **one common
76-cell periodic left background** on all sites at or below −80 − 392N
and zero on positive sites. The empty program needs only a 79-cell
transient. Every eventually repeating program also has a periodic
left tail, possibly with a different period.

For any final stage L, add any multiple of 2^(25 + 24L) ticks to
the schedule. The old data and all observations recur through stage L
on the same rays. Change just U at a chosen return. The resulting
change to all subsequent addresses and second writes through L still
holds after any further number of periods. The period is a sufficient
bound. The Python replay checks nearby ticks directly.

## Checked scope

All theorems are in `Rule30.Switch`. The entry import is
[SwitchChain](../../../Rule30/SwitchChain.lean).

* [SwitchStep](../../../Rule30/SwitchStep.lean) and
  [SwitchStream](../../../Rule30/SwitchStream.lean) prove the physical table
  and iteration on a single orbit.
* [SwitchSupport](../../../Rule30/SwitchSupport.lean) proves the common
  background. [SwitchOrbit](../../../Rule30/SwitchOrbit.lean) covers cycles.
* [SwitchEdit](../../../Rule30/SwitchEdit.lean) and
  [SwitchRewrite](../../../Rule30/SwitchRewrite.lean) prove the effects of
  independent bank replacements and of changing only U.
* [SwitchCarry](../../../Rule30/SwitchCarry.lean) and
  [SwitchReturn](../../../Rule30/SwitchReturn.lean) prove unrestricted carry
  length and repeated observations on original rays.
* [SwitchLoad](../../../Rule30/SwitchLoad.lean) and
  [SwitchChain](../../../Rule30/SwitchChain.lean) prove the exact whole-row
  comparison and the masked or selected result on all later writes.

The controller carries one bit. The program order stays fixed. The
recurrence repeats the same data on a finite range and supplies no
method for dynamically appending new instructions. A universal
simulation remains open.
