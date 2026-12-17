# Any five successor queues, selected by a fresh count

Choose five arbitrary states of the original
[five-rule FIFO](../../forward_loom_bobbin/fifo/README.md), including
their write phases and their full ordered lists of high residues. Set a
number R of [counter rounds](../logic_reel/README.md) and enter any two
unary operands m and n. In the unedited binary cyclic tag system, after
two installation sweeps and 6R + 84 further sweeps, the exact state is
the successor at index

    (m + n + 6R + 2) mod 5.

[Dial.rawChoice](../../../Rule30/BobbinLogicDialSource.lean)
has no restrictions on the operands or the five states.
`Dial.continues` identifies every later FIFO sweep.
`Dial.exhausted` proves binary exhaustion exactly when that chosen
FIFO drains. All copies of the operands are installed literally.
The input compiler never chooses the successor.

An [extension](../../../Rule30/BobbinLogicDialCarry.lean) chooses any
of five prefixes while keeping the full fresh count N = m+n+6R+2 in
a unary register. It also finishes at 6R + 84 sweeps from installation.
This form requires write phase four at all five returns.

## Live arithmetic

[Dial.collatz](../../../Rule30/BobbinLogicDialArithmetic.lean)
proves one conditional step with the same binary program on all inputs.

| New count N | Further sweeps | Register returned |
| --- | --- | --- |
| Multiple of five | 35 | N/5 |
| Other residues | 38 | 3N+1 |

One copy of each original input is reserved for the live counter.
After the initial additions these highs become zeros **as residues**.
They remain actual high commands. The selected program receives the
same N as a run of phase-four highs. On the two branches it uses
[Scale](../../forward_loom_bobbin/scale/README.md) to divide or triple,
with the additional pulse supplied by the second program.
`Dial.update` also allows doubling, multiplying by five, an independently
chosen nonnegative offset after each operation and arbitrary successor
prefixes.

## The five-way selection

The [source template](../../../Rule30/BobbinLogicDial.lean) has
only literal words, generated pulse trains and concatenation. Every
train in the selector has N copies of residue three. All clocks are
part of the original queue. One of five pins must fire at each position
of the desired output word.

1. **Address.** At pin a put one train before 4−a more threes,
   25 zeros, a+1 threes and four further trains. Starting at phase
   zero, each zero writes residue N+4−a modulo five. The total of
   5N+5 threes restores the write phase.
2. **Isolation.** Apply the 21 prescribed phases
   `112324433023131114010`. All 25-letter runs except the run of
   fours disappear. The selected run becomes a [42-high marker](../../../Rule30/BobbinLogicDialMark.lean).
   All five alternatives restore the 21 outside phases.
3. **Selection.** Under `13140011` the marker emits a single zero
   residue and changes the outgoing phases to `03312303`. A
   [37-high steering word](../../../Rule30/BobbinLogicDialRoute.lean)
   writes exactly one three under **either** history, without
   changing that history. Surround each pin with five such words.
   Put r of them before the pin and the rest after it. One further
   sweep converts the selected zero to r. The other pins leave no
   residue.
4. **Composition.** A [column of five pins](../../../Rule30/BobbinLogicDialColumn.lean)
   has fixed outside phases, independent of which pin fired.
   [Drift](../../forward_loom_bobbin/drift/README.md) restores
   phase-four boundaries between columns. Each column delivers
   one arbitrary high residue in 31 sweeps.
5. **Unequal lengths.** Start each [padded record](../../../Rule30/BobbinLogicDialPad.lean)
   with three ones and select two more residues. Under phases 333
   the words `11141`, `11114` and `11111` emit a two, a three and
   nothing respectively. These are the letters and padding of the
   [Exact](../../forward_loom_bobbin/exact/README.md) key.
   One last sweep returns the complete requested FIFO.

The clocks account for 6R + 49 sweeps to generate N, 31 for each
column running in parallel, three for the padded records and one for
the final key.

## Size and replay

Let W be the sum of the five key lengths. The ordinary installation
uses [50 counter pairs per padded position](../../../Rule30/BobbinLogicDialSize.lean).
Its binary length is the length at m = n = 0 plus exactly
1500 W (m+n). The [full bound](../../../Rule30/BobbinLogicDialBudget.lean)
is linear in W and cubic in R, with large constants. The arithmetic
extension uses one extra counter pair. This is a finite choice with
consumed control. No unbounded execution or physical Rule 30 alarm
follows from these statements.

The [replay](bobbin_logic_dial.py) shares equal subwords in a binary
concatenation tree. At a node with left child length L, the right child
starts L phases later modulo five. Each leaf appends exactly the
binary word for its rule on a high, or nothing on a low. The simulator
never uses the sum to direct a transfer.

For R = 1 and m = n = 0 the example has 2,760,327,226 binary cells.
After 59,684,576,308 literal commands the FIFO has write phase one
and the single residue four. At most 13,741 distinct nodes were
needed on any sweep. The arithmetic tests use larger installations.
They check N = 8 returning 25 and N = 10 returning 2.

```sh
python -m research.bobbin.logic_dial.bobbin_logic_dial
python -m unittest tests.python.bobbin.test_bobbin_logic_dial
lake build Rule30.BobbinLogicDialBudget Rule30.BobbinLogicDialArithmetic
```
