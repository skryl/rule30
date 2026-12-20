# Every new command updates a growing word

A Rule 30 row can receive a sequence of independent commands. Each
arrival adds a register at a new address and can change all earlier
registers. After n arrivals **all 2ⁿ register words are possible**.
In a diagnostic copy, replacing any subset of the n current registers
has a distinguishable effect on those n rays at every later tick.

The observer reads raw cells on moving rays at sparse times. Any finite
number of arrivals uses blank backgrounds on both sides. Infinitely many
arrivals use a sparse right-hand program, generally nonperiodic. This
construction has no stationary alarm or cyclic tag controller.

A [four-state extension](FOUR.md) carries two live bits through every
record. It supports all sixteen Boolean gates and a single trigger
that can update an arbitrary subset of older registers.

## Four arrivals in 57 ticks

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_bank 1011
python -m research.bobbin.relay.bobbin_relay_bank 1011 --flip 2 2
python -m research.bobbin.relay.bobbin_relay_bank NH
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_bank.py
lake build Rule30.BobbinRelayBankDemo
```

A command bit b takes one variable cell. A zero appends 0 and preserves
every existing bit. A one appends 1 and complements every existing bit.

| Tick | Sites read in order | Unmodified 1011 | Separate copy |
| ---: | --- | --- | --- |
| 1 | 1 | 1 | 1 |
| 7 | 7, 18 | 10 | 10 |
| 19 | 19, 30, 46 | 011 | 011 |
| 57 | 57, 68, 84, 113 | 1001 | 0011 |

Immediately after reading tick 19, the separate copy toggles only site
46. The change reaches site 84 on its own ray and also changes the
oldest register at site 57. With commands 1010 the same intervention
changes all three old registers. The fourth register is unaffected.
[Demo.redirected](../../../Rule30/BobbinRelayBankDemo.lean) checks the
precise response for all sixteen settings. The ordinary run has no edits.

These short demonstrations have their own proven spacings and dates.
For the four-command run place records at 0, 11, 27 and 56. For the
two-command run use sites 0 and 13 and read at ticks 3 and 15.

## A programmable boundary

Use two switches per record to choose any unary Boolean function. Each
five-cell record is shown in increasing physical order.

| Opcode | Record | Effect on bit arriving from higher addresses |
| --- | --- | --- |
| I | 11100 | Preserve |
| N | 01100 | Invert |
| L | 01101 | Return 0 |
| H | 11101 | Return 1 |

At each checkpoint, the bank contains all suffix results of composing
the admitted functions, starting with zero at the higher end. When a
new high arrives, all older bits change back to the nearest L or H.
That reset and everything before it keep their values. Later commands
can thus rewrite arbitrarily long suffixes independently of an old
prefix. The location of the reset is encoded in the initial program.
The general [propagation theorem](../../../Rule30/BobbinRelayBankOrbit.lean)
covers every record sequence and address.

## The general clock and proof

Use address p₀ = 0, date Tᵢ = 2^(pᵢ+4) − 1 and next address
pᵢ₊₁ = pᵢ + 2(Tᵢ+1) + 1. At date Tᵢ read site Tᵢ + pⱼ for
all j ≤ i. The gap keeps the remaining program outside every reading's
causal cone. This very large clock establishes existence for arbitrary
lengths. It is unnecessary for the short replays above.

For the finite prefix ending at record i the entire nonnegative
moving frame returns to its initial contents x **one tick after**
the reading. This follows from [Pulse.periodic](../../../Rule30/Pulse.lean).
Therefore the preceding frame y satisfies

```
y[j] = x[j] XOR (y[j+1] OR y[j+2]).
```

Solve this equation from higher sites towards lower ones to verify
the record table. Blanks pass a valid carry unchanged. This calculation
describes what the forward orbit has already produced. Neither an
inverse step nor a reset to a chosen row runs during execution.

For unbroken I and N commands the register vector is the list of
suffix XORs. Taking differences of adjacent desired values gives
a command word that produces any prescribed register vector. Changing
that vector in a diagnostic copy cannot erase its effect. The highest
address where the copies differ has identical inputs from both higher
rays forever. Its value therefore differs at every tick by the Rule 30
XOR. The same argument distinguishes any two finite input prefixes
before an identical infinite stream of future commands.

* [Bank](../../../Rule30/BobbinRelayBank.lean) gives both layouts,
  literal operand sites and the record calculation.
* [BankOrbit](../../../Rule30/BobbinRelayBankOrbit.lean) proves the
  simultaneous readout, update, reset and infinite trajectory.
* [BankLive](../../../Rule30/BobbinRelayBankLive.lean) proves
  arbitrary word capacity, preservation of distinct inputs at every
  tick and the simultaneous replacement experiment.
* [BankDemo](../../../Rule30/BobbinRelayBankDemo.lean) checks the
  two short clocks and the effect of the edit on older registers.

The bank has unbounded information capacity. The update crossing each
record still has only one bit of control. Edited copies remain
distinguishable, but they need not follow the original program semantics.
An internal controller would have to read selected old values into
subsequent decisions and route a halt signal to a stationary detector.
