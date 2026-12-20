# Four-state transfers and an arbitrary subset write

The [one-bit bank](BANK.md) stops an update at the first reset.
This extension can skip any number of protected registers, change
selected ones beyond them and keep growing. **One physical trigger
can affect any chosen subset of earlier registers.** Each register's
selection bit is set once at initialization.

A separate set of 64 commands handles two signals. A command reads a
pair (x,y), emits any Boolean function of those two bits on one output
and any unary function of x on the other. Both outputs enter the next
command. Every suffix result appears in the same physical row.

## Replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_four
python -m research.bobbin.relay.bobbin_relay_four --long
python -m research.bobbin.relay.bobbin_relay_four --search
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_four.py
lake build Rule30.BobbinRelayBankFourLogic Rule30.BobbinRelayBankFourStore Rule30.BobbinRelayBankFourSwitch Rule30.BobbinRelayBankFourDemo
```

The short demonstration places an old control C and a new trigger H
on a blank background. Site 15 at tick 1 reads NOT C. At tick 41,
the trigger appears at site 63 and the result at site 44. In a
separate trial, flip site 15 immediately after tick 1.

| C | H | Normal site 44 | Edited site 44 |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 1 |
| 1 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 |

The [short proof](../../../Rule30/BobbinRelayBankFourDemo.lean)
checks the two complete register readings, including the unchanged
trigger. This finite experiment has its own timing and widths.
The long replay instead evolves all eight standard 26-site records
on blank backgrounds through a full return at tick 32,768.

## Updating exactly the selected registers

Install triples (A,B,C). Each triple uses the same 26-site record
width. The initial raw sites have the following variable offsets.

| Offset | Contents |
| --- | --- |
| 9 | A |
| 15, 17 | NOT B, B |
| 19, 25 | C, C |

At stage n the new register starts at Bₙ. Every older register i
changes by XOR with Cᵢ AND Aₙ. For example, give four old registers
selection bits 1001. A new one trigger changes just the first and
last. Their previous values and the two middle values are unrestricted.
All old bits represent actual sites on right-moving rays.

[Mask](../../../Rule30/BobbinRelayBankFourMask.lean) proves the update
for arbitrary lengths, including infinitely many arrivals on a common
sparse right-hand program. Any finite prefix of triples can be changed
without altering either exterior beyond that prefix. Taking a finite
number of commands instead gives ordinary finite patches between two
blank backgrounds.

[Arm](../../../Rule30/BobbinRelayBankFourArm.lean) locates the
complemented trigger **after all previous bank writes**. On a partial
return of the active prefix the trigger's neighbors are fixed ones.
One tick later the two possible inputs still differ at just one
cell in the relevant cone. [Switch](../../../Rule30/BobbinRelayBankFourSwitch.lean)
proves that changing only that cell reverses the next update at exactly
the selected old addresses. It preserves all unselected outputs and
the newly written register. This is a diagnostic on a separate copy.
The ordinary run has all data installed initially.

## Reading two signals at each address

At the sampling tick T let p be a record's first address in the
right-moving frame. The raw sites T+p−3 and T+p hold x XOR y and y
respectively. XOR of those readings recovers x. Four ticks after the
sample, the isolated prefix returns. As in the one-bit bank, later
records stay outside the causal cones up to the sample.

For each of the four ticks before the return, record the pair
(u, u OR v) on two adjacent rays. This has only three values.
Moving one site left updates the four pairs using the known initial
bit there. Six blank sites preserve each of four selected signals,
so arbitrary multiples of six work between records.
[Gap](../../../Rule30/BobbinRelayBankFourGap.lean) and
[Board](../../../Rule30/BobbinRelayBankFourBoard.lean) connect this
calculation with ordinary forward evolution.

The search enumerates joint actions on these four signals and the
idle input. [Logic](../../../Rule30/BobbinRelayBankFourLogic.lean)
checks the resulting 64 masks. Sixty have width 46. The remaining
four have width 43. Port positions depend on the widths, while all
dates depend only on the number of records admitted. The mask bank
above uses one uniform width for all triples.

## Probing a stored operation

Eight [reversible commands](../../../Rule30/BobbinRelayBankFour.lean)
form the dihedral group of order eight. For command (a,b,c) use

```
(x,y) ↦ (x XOR a, y XOR b XOR (c AND x)).
```

Order matters. A controlled toggle followed by an unconditional
x-toggle gives a different result from reversing those commands.
The conditional flag c sets the record width. Operands a and b leave
all dates and addresses unchanged.

[Orbit](../../../Rule30/BobbinRelayBankFourOrbit.lean) reads all the
suffix products applied to (0,0). A [fixed probe](../../../Rule30/BobbinRelayBankFourProbe.lean)
applies them to (1,0) instead. The pair of readings determines each
entire operation. A second identical probe restores all prior readings.
A fresh high input can then select the other branch again.

[Store](../../../Rule30/BobbinRelayBankFourStore.lean) inserts two probes
after each command and proves that every vector of n operations is
attainable across the n data addresses. The 8ⁿ count includes the
conditional flags encoded in the layout. Without changing widths,
two independent operand bits per command remain available.

[Repeated reads and generated requests](BUS.md) add a raw tap for
ordered replay and literal operands for nonlinear broadcasts.

## What remains

All observations use a moving address and prescribed dates. The
bank has unbounded simultaneous capacity, but each suffix still acts
on four states. At any one fixed port the composition therefore belongs
to a finite set. The mask switches are installed once. An autonomous
queue would need to address previously written data using generated
state, launch subsequent instructions and drive a stationary alarm.
No such reduction follows from these bank results.
