# A universal five-phase machine with external positive delays

**Rule 30 universality is still open.** There is now a precise way to
separate computing a halt from moving a bit. [Lean](../../../Rule30/PentaTernSource.lean)
proves that one fixed five-phase board reports if and only if the input
counter computation halts. It reports arbitrarily late if it ever
reports. This theorem includes a specific external wiring operation.
Removing that operation is essential.

## What the row computes

Start from [the idle clock](../../../Rule30/PentaCordSeed.lean) with an eight-cell
packet on sites 0 through 7. The far west is periodic and the east is
blank. The initial counter input supplies a finite list of one-hot
bundles to the external wires. A blank bundle contains no high bits.
At block k the clock is at tick 39k and the reference point is −18k.
The following table uses coordinates relative to that point.

| Event | Tick | Site | Operation |
|---|---:|---:|---|
| Contact | 0 | −1 | Leave a low alone, assign a high when scheduled |
| Output | 8 | −1 | Read a single physical cell |
| Return | 39 | −18 through −11 | Eight ordinary cells carry the next state |

For each visit the same list of contacts runs. Each contact either
stays low or takes the value of one specified bundle line. A low at
the input pin is already present by [Tern.low](../../../Rule30/PentaTernSwitch.lean).
The clock takes care of changing the five-state packet. The packet is
in phase 0 or 1 at visit boundaries, encoding the one persistent bit
of [Triad](../triad/README.md). The other phases are workspace during
the visit. The physical signal at a fixed offset inside each visit
is the halt report.


A test for a particular phase and input set works as follows.

1. Rotate the desired phase to 2 using low commands.
2. For each allowed input line, feed five copies of the line.
   Five lows preserve the packet. Five highs exchange phases 2 and 4.
   At most one line can be high.
3. Read the low-command contact eight ticks into the next block.
   This cell is high exactly in phase 4.
4. Complete five low commands, repeat the line groups, and undo the
   original rotation. The old phase is restored.

This [nondestructive test](../../../Rule30/PentaTernRead.lean) drives the halt
pin and each label of three child bundles. A child label includes the
producing phase. This keeps each test to one phase and one set. A final
group of commands `0 b 0 b b` for each toggling line b XORs the
persistent bit. There is no reset between visits.


## What the wires do

Number visits from zero. Let N be the initial number of tokens and
T the fixed number of blocks per visit. For every visit j, child
i in 0,1,2 and label a, there is a single source at block
`k = T*j + read(i,a)`. Every necessary copy goes to a contact at
block `m = T*(N + 3*j + i) + write(a,r)`. The index r enumerates
the fixed list of occurrences for a. Equivalently

    m = 3*k + T*(N+i) + write(a,r) − 3*read(i,a)

The dates are independent of the packet contents. Only the first N
bundles come from the input. Every other assigned bit is an unmodified
earlier reading. No scanner decides if the program is done. The board
itself produces a one-bit report at an appointed moving position.

[Wired](../../../Rule30/PentaTernStream.lean) specifies this interface at the
bundle level. [Actual](../../../Rule30/PentaTernWires.lean) realizes it by causal
recursion. The [batch induction](../../../Rule30/PentaTernBatch.lean) consumes
one generation and writes the next. The [trace theorem](../../../Rule30/PentaTernStage.lean)
identifies a report somewhere in that generation with the Triad halt
flag. The final reduction applies to every counter input, with no
bound on the number of visits.


## Replay

```sh
make orbit_fast
python -m research penta_tern
python -m research penta_tern --cone
python -m unittest discover -s tests -p test_penta_tern.py -v
```

The three-instruction transfer example uses 828 labels, 42,550
blocks per token and a halt sample at offset 224. With both counters
zero the first report occurs at visit 481. The fast local replay
caches ten 39-tick physical returns and skips identity tests.

The second command evolves the entire cone on a small closed set of
labels, with a precomputed schedule of reads and writes. The larger
whole-cone test mixes a decrement label with a halt label. The first
decrement changes the carry to 1, suppressing the next halt. A second
decrement restores carry 0. Reports occur at visits 3, 7 and 13,
including a delayed child of the suppressed halt. This diagnostic uses
a synthetic token string. The all-input claim comes from Lean.

## The physical gap

A positive bit must get from its source to **all** of its scheduled
contacts for arbitrarily many generations without disturbing the other
contacts or the packet. The phase clock used here is deliberately
shielded from the east. A compatible admission mechanism and a growing
transport medium are still needed. A fixed local alarm would then need
to receive a report inside the same orbit.
