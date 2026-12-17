# A unique final one for any marked cyclic tag system

**A program can arrange its own halt signal.** Given a cyclic tag
program with a marked slot, Drain builds an ordinary binary cyclic
tag program. Its table depends only on the source program, the mark
and a bound on appendant width. Its input is computed from the source
word. It has no deadline.

For every input the following events are equivalent.

* The original program encounters a one at its marked slot.
* The compiled queue contains exactly one bit, a one.
* The last instruction of the compiled table reads a one.
* The compiled queue empties.

The two middle events occur together **exactly once** in an accepting
run. The following pop clears the tape. If the original queue empties
without a mark, the compiled program keeps running silently.
The equivalence includes an empty marked appendant and arbitrarily
many marks in one pass.

[Lean proof of equivalence](../../../Rule30/DrainCompiled.lean) ·
[Uniqueness and phase](../../../Rule30/DrainUnique.lean) ·
[Queue application](../../../Rule30/DrainQueue.lean) ·
[Executable compiler](drain.py)

## What changes for Rule 30

The [source theorem](../../project/proof_plan/README.md) uses a marked instruction.
[Join](../../forward/join/README.md) and [Duo](../../compass/duo/README.md) sense an empty
queue. Drain connects the two for any table. With Join, halt exactly
when the two right probes coincide on a zero. Neither probe writes
to a cell.

The probes still need steering. Their trajectories depend on past
reads and on external positions that can grow without bound. Removing
the labels leaves an ordinary zero. It occurs on many nonhalting
rows. **An intrinsic Rule 30 halt signal is still open.**
At genuine command opening number `n` in the compiled program, the
Queue clock reads a power of eight precisely on the terminal pop.
The age there is `8^(n+1)`. That is also the next empty launch.
The exponent is a multiple of the compiled period. The
[power calculation](../../../Rule30/CompassAbacusPower.lean) is shared with
the [direct two-counter compiler](../../compass/abacus/README.md). A power of
eight on an arbitrary row carries no such guarantee.

## Example

Take appendants `1` and the empty word. Mark slot 1 and start on
`10`. The first mark arrives on a **generated** one. Slots and
pop counts start at zero.

| Source steps | Slot | Source tape | Completed binary pops |
| ---: | ---: | :--- | ---: |
| 0 | 0 | `10` | 0 |
| 2 | 0 | `1` | 28,560 |
| 3 | 1 | `1` | 89,462 |

The last line is the start of the marked pass. The compiled table
has 340 entries. After 111,179 pops its tape is exactly `1` in slot
339. After 111,180 pops the tape is empty in slot zero. These numbers
count cyclic tag operations. The underlying cellular evolution can
take far longer.

## Why the mark survives a whole pass

A compute pass consumes the old source tape from left to right.
Every input bit advances the source phase. A one emits its appendant.
A one in the marked phase also emits a warning letter. Filtering out
the warnings and clock letters yields the exact next source tape.
The [proof](../../../Rule30/DrainPass.lean) allows an arbitrary suffix already
behind the unread data.
A single parity check would miss two marks. To detect every nonzero
count, each check removes alternate warning letters and remembers the
parity of the count before removal. An odd count sends the machine to
its terminal operation. For instance, four marks become two, then
one, which triggers the stop.

A timer tells the program when it has checked enough digits. It
starts with the least power of two covering the input length, with
one clock letter even for empty input. Each compute pass replaces
each clock letter with a power of two covering the maximum appendant
length. All these new clocks start active. Between checks, alternate
active clocks become inactive. An odd active count ends the checks
and restarts computation. If the initial active count is `2^k`,
there are at most `k+1` checks, enough for every possible mark count
including exactly `2^k`. Both filters preserve all the data.

[Count bounds](../../../Rule30/DrainCompute.lean) ·
[Clock and warning filters](../../../Rule30/DrainFilter.lean) ·
[Parity proof](../../../Rule30/DrainParity.lean) ·
[Unbounded execution](../../../Rule30/DrainReach.lean)

## How a binary table implements the passes

Five letters encode zero, one, warning, inactive clock and active
clock. For a source with `n` slots, the finite control has `3n` states
and a running sum modulo `2n`. The sum counts data, warnings or active
clocks according to the pass. Each letter has a single set bit.
The offset identifies the letter. Its block length advances the
instruction index by zero or one stride modulo the table period.
The stride is `42n+1` and the period is `2n(42n+1)`. Each logical
pass uses two trips through the binary queue. The first writes
equal-length blocks followed by a delimiter. The second uses the
total residue encoded in the current phase to rewrite the blocks
for the next job. On a stop, that second trip discards the data and
emits only a string of zeros followed by a single one. Every ordinary
block ends with a zero. Only the stop trailer can present a one to
the final instruction.

[Table construction](../../../Rule30/DrainTable.lean) ·
[First trip](../../../Rule30/DrainFirst.lean) ·
[Second trip](../../../Rule30/DrainCopy.lean) ·
[Every intermediate pop](../../../Rule30/DrainTerminal.lean)

## Reproduce

```sh
lake build Rule30.DrainQueue
python3 -m research drain
python3 -m research drain --rules '' --mark 0 --word 1111
make orbit_fast
python3 -m unittest discover -s tests -p test_drain.py -v
```

The [tests](../../../tests/python/general/test_drain.py) compare the complete 340-entry
example and its seed against [Lean output](../../../tests/DrainReplay.lean).
They also compare the sparse replay with an independent single-pop
interpreter, including the terminal pop. The small-table sweep checks
all two-entry tables of appendant length at most one, both marks and
all words of length at most three for two source passes.

On AVX-512 systems, `python3 -m research drain --native avx512` also replays
a **separate** one-entry Queue seeded with a singleton one and an
empty appendant. The probes first share a zero on tick 35,629 at
site 35,603. The full physical compiled example is beyond direct
replay. The Lean theorems cover arbitrary lengths and times.
