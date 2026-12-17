# All two-counter tables with an external clock

The [short input](../short/README.md) below this construction keeps the
same initial data on a separate orbit for each program and input.

[TwoRayWalk](../../../Rule30/TwoRayWalk.lean) proves that a reader can follow
**every finite two-counter program**, starting from either register
at any natural value, for any number of instructions. It observes
one unmodified Rule 30 trajectory, a single 1 at site 14 between blank
tails. The changing initial phase represents the input and program
counter. In that version the reader knows the finite program. The
[stored version](#a-program-inside-the-initial-patch) below also
recovers the program from the row at each step.

The distinction between a physical gate and an external clock matters
here. Rule 30 really computes the zero branch on three raw cells. The
reader uses that result, shifts two unary words according to the
instruction, and finds the first later phase matching the new record.
It can require unbounded observation, memory and waiting. The construction
does **not** give a fixed stationary halt alarm.

```
lake build Rule30.TwoRayWalk
python -m research two_ray 2 1
python -m unittest discover -s tests -p 'test_two_ray.py'
```

## A zero test in fourteen ticks

In right-moving coordinates, site *j* means physical cell *j+t* at
the start of an instruction at tick *t*. The [gate](../../../Rule30/TwoRayGate.lean)
uses a 29-site cone starting at site 5. Only the first ten sites can
be nonzero.

| Site | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Value | 0 | any | Y positive | select X | 1 | 1 | X positive | 1 | 1 | 1 |

At tick *t*+14 the physical cell *t*+19 is high exactly when the
selected register is zero. `Gate.force` proves the same truth table
after assigning just the three input cells independently. In
particular, flipping the selected positive bit alone reverses the
result. The scalar replay exercises all 64 combinations of original
and substituted inputs.

[TwoRayHead](../../../Rule30/TwoRayHead.lean) proves these contexts actually
occur on the marker orbit. The first six [carry rays](../../transit/front/README.md)
are at 13, 11, 10, 8, 7, 5. Fixing the three spacers leaves the other
three inputs free, simultaneously with any finite data on higher rays.

## What the reader does

The [record](../../../Rule30/TwoRayCode.lean) contains the six gate bits, one
halt bit, a one-hot instruction label, and interleaved unary data.
The leading unary beads are the X and Y inputs to the gate. Each
register ends at its first missing bead. Higher bits of that lane can
be arbitrary. A record for *M* labels needs 7 + *M* + 2 max(X,Y)
carry rays. The same code applies at every instruction.

[TwoRayTransfer](../../../Rule30/TwoRayTransfer.lean) uses the measured gate
output to choose the next label on DECJZ. Its data operations are
prefixing a one, removing a leading bit, or copying. The reader sees
the current record and the emerging candidate record. It can scan
both registers as unary words, without converting them to integers.
The starting search uses only the initial configuration.

After the gate, begin a candidate at tick *t*+15. Compare the
requested record in increasing ray index. If bit *i* disagrees, wait
2^*i* ticks. This complements that bit and preserves the whole
already matched prefix. Continue at the next bit. The result is the
first matching tick at or beyond *t*+15. For a new record of width *w*
the extra delay is less than 2^*w*. The time jumps, sparse addresses
and need to refer to the previous record are real costs of the reader.

For the example that transfers X into Y and then debits Y once, the
reader sees the following checkpoints.

| Tick | Label | X | Y | Gate result |
| ---: | ---: | ---: | ---: | --- |
| 7263 | 0 | 2 | 1 | positive |
| 12567 | 1 | 1 | 1 | increment |
| 25695 | 0 | 1 | 2 | positive |
| 50045 | 1 | 0 | 2 | increment |
| 72293 | 0 | 0 | 3 | zero |
| 192637 | 2 | 0 | 3 | positive |
| 221245 | 3 | 0 | 2 | halt |

The example implementation evaluates the exact finite rightmost part
of the moving row. No higher bit can alter those cells. Its runtime
grows exponentially with record width.

## What remains open

`trajectory` proves the simulation at the chosen checkpoints and
`correct` proves equivalence to a high halt tap at one of them.
`alias` also proves that ignoring qualification fails, since the same
tap goes high within 64 ticks of **any** time even for an infinite
loop. A genuine universality proof still needs the physical system
to enforce which transitions count, together with a fixed detector
that is silent at all intervening times.

## Chronological reader

[TwoRayOnline](../../../Rule30/TwoRayOnline.lean) gives a different clock for
the same tables, initial phases, selector and data format. This reader
never returns to an earlier time. It has a finite header for the fixed
table and keeps a live bit for each lane. It requires unbounded clocks
and addresses. All its operations are on read-only measurements.

```
python -m research two_ray_stream 2 1
python -m unittest discover -s tests -p 'test_two_ray*.py'
```

The sample reaches exactly the same seven configurations with 709
measurements, ending at tick 284385341. Only the fixed header uses known
distances. The test for the growing program blocks all lookups beyond
its header. Earlier-row accesses raise an error in the replay backend.

**Find the next position.** To discover carry ray *i*+2, begin one cell
left of the last known ray in the moving frame. Compare that site twice
with a separation of 4·2^*i* ticks. Equality advances the search by
one cell, with 16·2^*i* ticks from one trial start to the next.
The first difference is exactly the new ray. This works at any starting
time by [the rightmost-difference proof](../../../Rule30/TwoRayHunt.lean).
Five consecutive distances suffice to select the previous, current
or following slot of a lane.

**Read the original operand again.** At the end of this search the
time since the instruction began is a multiple of 16·2^*i*. The bits
through index *i*+2 have all returned to their original values. Read
the one needed for this slot. The previous bit of the same lane keeps
the output zero once a terminator has been seen. The first two beads
per lane are available in the finite header. See
[TwoRayStream](../../../Rule30/TwoRayStream.lean) for the actual operations.

**Test the candidate.** Start the trial clock one tick behind the
reference clock. On a mismatch at bit *i* increase this gap by 2^*i*.
The gap stays smaller than the time to the next address search.
The checked prefix remains intact, and the first jointly exhausted
pair ends the data scan. The following trial starts the next
instruction. `Hunt.trajectory` proves all step counts. The earlier
alias obstruction still applies to every unqualified halt reading.

## A program inside the initial patch

[TwoRayInput](../../../Rule30/TwoRayInput.lean) supplies a single binary
`Encoding` with blank left and right tails. Given a finite table and
an initial configuration, `Stored.input` forms the record below. Set
*m* to the highest label, so that there are *m*+1 instructions.

| Rays in order | Length | Purpose |
| --- | ---: | --- |
| Control and data header | 7 | fixed gate, two positivity bits, selector and halt |
| Size | *m*+1 | *m* zeroes and a one |
| Instruction table | (3+2*m*)(*m*+1) | three flags then two destination fields per instruction |
| Active label | *m*+1 | one hot |
| Remaining unary slots | 2 max(*X*, *Y*) | interleaved through the longer terminator |

The flags are halt, decrement and select X. A destination field has
one bit per label strictly below *m*, with all zeroes denoting *m*.
Decrement stores the nonzero destination first. Increment repeats
the same destination. Halt uses label 0 for both unused fields.
[ROM.recover](../../../Rule30/TwoRayROM.lean) recovers even a one-label table,
whose destination fields have length zero.

The encoder finds the first phase *a* matching just this initial
record. It places the finite Rule 30 patch of width 2*a*+1 ending
at 14. `Stored.prepare` proves equality on the entire line. Under
the subsequent unmodified evolution, `Stored.observed` relates
elapsed ticks to the absolute marker phases. No future instruction
dates are part of the patch.

[Stored.advance](../../../Rule30/TwoRayInterpreter.lean) takes one argument,
the current phase. The first high bit after the header determines
*m*. The finite control then comes from the table and active label
at that phase. The 14-tick test is unchanged. The reader copies
the table while scanning for the next record in the same orbit.
`Ready.advance` preserves the full record, `size_unique` and
`unique` exclude ambiguity, and `Stored.accepts` proves that the
halt bit at one of these dates is high exactly for halting inputs.

A table and a configuration are thus present at every selected date.
**Selecting those dates remains external.** The reader can scan
arbitrarily far, retain a table of arbitrary size and keep unbounded
timers. The halt trace at all intervening ticks is unconstrained.

## Replaying a stored program

```
lake build Rule30.TwoRayFast
python -m research two_ray_stored
python -m research two_ray_stored --axis Y
python -m unittest discover -s tests -p 'test_two_ray*.py'
```

The two-label example starts both registers at 1. Instruction 0
decrements X and repeats on a nonzero test, or jumps to halt at
instruction 1 on zero. The optional flag selects Y instead.

| Absolute phase | PC | X | Y | Gate result |
| ---: | ---: | ---: | ---: | --- |
| 4,621,791 | 0 | 1 | 1 | nonzero |
| 8,596,963,045 | 0 | 0 | 1 | zero |
| 17,187,837,245 | 1 | 0 | 1 | halted |

[The reader](two_ray_stored.py) uses 361 chronological probes.
`observe` receives a phase and a probe function. `replay` checks
each recovered table, label, complete record and branch against a
separate source run. Only the checker steps the source machine.

[The replay backend](two_ray_columns.py) avoids billions of scalar
ticks. For each distance from the right edge, store its time series
over one period of the prefix through that distance. The next
column starts low, then toggles on the OR of the previous two
columns. A parallel prefix XOR computes the block. If its last
update leaves the new cell high, append the complemented block and
double the period. The reader still sees only the requested cells.
Space here is exponential in the number of carry rays. The example
skips directly to the initial marker phase, so it does not need to
materialize millions of initial cells.

[TwoRayFast](../../../Rule30/TwoRayFast.lean) gives a packed Lean evaluator
and proves equality with the original encoding. The repository
cross-check compares all bits of four smaller finite input patches
and the entire two-label binary record between Lean and Python.

## Two limits on detecting halt

[Boundary](../../../Rule30/TwoRayBoundary.lean) identifies the rightmost
physical difference between any two phases disagreeing first at
carry index *k*. It is exactly ray *k* at **every** later tick, even
though the remaining cells between carry positions were never assigned.

Consider this [fixed table](../../../Rule30/TwoRayBlind.lean) starting at 0
with Y empty. State 0 tests X, going to 1 on positive and halting on
zero. State 1 tests X, returning to 0 on positive and staying at 1 on
zero. Even X halts. Odd X loops.

* Compare X = 2*n*+1 and X = 2*n*+2. The first unequal carry digit is
  34+4*n*, the first X slot after their common positive prefix.
  Everything strictly to its right agrees forever. For **any** fixed
  moving cut, `Boundary.impossible` rules out even a predicate on
  the entire infinite history of the half-line to its right.
* [Suffix](../../../Rule30/TwoRaySuffix.lean) removes the spatial bound for a
  different class of observations. Every starting row is another
  phase of the same moving trajectory. Halting starts occur at
  arbitrarily large phases. Any instantaneous moving-frame test
  that eventually succeeds on every halting input must therefore
  succeed arbitrarily late on **every** input. In particular
  `no_anywhere` excludes any fixed word sought anywhere in space
  over all ticks. A finite spacetime pattern also gives such a
  predicate by evolving the given row for its finite duration.

These restrictions concern this compiler. A detector at a fixed
physical location moves farther from the right edge every tick.
Neither theorem rules it out. The external observation dates also
use information outside the bounded moving strip.
