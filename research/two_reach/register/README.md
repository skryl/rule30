# A two-bit program counter on an uninterrupted Rule 30 orbit

`Rule30.TwoReachRegister` proves an addressed branch at every round of
an infinite stream. Each round provides four independent tests and a
pair of destination addresses per test. If the two carried bits give
address `q`, the next address is `target[q][answer[q]]`. Any of the
four tests can ask whether a two-counter program first halts at a
specified step, or whether two programs first halt together by a
given step. The initial controller uses the test devices and branch
tables. It never needs a trajectory of the program counter.

## Physical interface

The four values 0, 1, 2, 3 use eight-bit packets 78, 238, 50, 178,
respectively, with the least significant bit at the leftmost site.
The spare hardware state is packet 26. At each instruction boundary,
the register low and high bits are cells 7 and 4. Cell 5 is high
exactly on a nonzero value. After `N` turns the time is `13*N` and
the origin is `-6*N`. No packet is reinserted.

* `check` verifies 256 constant four-map sequences. A live query acts
  as a five-cycle for true and identity for false. Three copies of
  the same query interleaved with four static maps suffice to apply
  any four-state update on true and leave all four states fixed on
  false.
* `branch` combines two such sequences, reversing polarity in the
  first and merging adjacent static maps. This realizes every pair
  of branch tables. An instruction costs `82 + 6*Q` turns for a
  query costing `Q`, including a two-turn marker and a ten-turn
  correction.
* `physical` proves the three sites for every instruction.
  `independent` separates the initial eight cells from the rest of
  the controller. `actual` supplies an exact finite patch with blank
  exterior through any chosen boundary, using `19*N` cells on the
  left. `periodic` proves eventual periodicity of the initial left
  tape when the device stream eventually repeats.
* `selects` proves the addressed transition directly between two
  pairs of physical sites. The four questions are evaluated even
  at unused addresses. Each of the 16 possible answer patterns has
  one conditional instruction. Its guard is a balanced conjunction
  of four live tests, built from cycle commutators. Exactly one
  instruction applies its destination table. The guarded table
  uses the actual register as its index. No term of the compiler
  evaluates the tuple of answers to select an instruction.
* `clock` gives an exact round duration of
  `208*(82 + 6*(720 + 4*sum(Q)))` ticks. This includes all 16
  guards and is independent of the answers, targets and carried
  address. `fixed` gives eventual periodicity for an eventually
  periodic stream of four-question rounds.

## One-site intervention

At the start of any instruction, flip site 7 in a comparison orbit
and leave all other cells intact. At the next boundary, the result
agrees with having changed the input state by the permutation
`[0,1,3,2]`. The high bit controls whether the low-bit edit
survives. The proof uses the physical packet and its first two
turns, including a certificate for each edited packet. `rejoins`
proves the complete next packet and the unread controller, so
`future` holds at every later instruction. `next_changed` and
`changed` extend this to address selection at a round boundary.
There is no intervention on the ordinary orbit.

## Verification and scope

`two_reach_register.py` generates the constant library, compiles
single and addressed tests, and replays finite prefixes.
`tests/python/two_reach/test_two_reach_register.py` compares the packed library
against the Lean source, checks all 65,536 table pairs, executes
all 16 address patterns using the verified two-turn maps, and
uses direct Rule 30 light cones for multi-instruction streams
and single-site interventions.

Only two bits persist through this interface. The observer follows
the moving register. The controller can be infinite and need not be
ultimately periodic for arbitrary test streams. The construction
does not establish unbounded writable memory or universality.
