# A stationary alarm after any finite sequence of generated commands

[Tag.compiled](../../../Rule30/PentaSpliceBellSimulation.lean) connects an
arbitrary finite [Splice](../splice/README.md) program to a stationary
Rule 30 alarm. The one-bit accumulator executes OR and NOR operations.
Every operation creates a bit of the next physical instruction.
A cyclic tag program has a pair of commands for that operation.
The new register value and its complement are its next two heads.
The alarm occurs exactly when that source empties.

The number of operations n is unbounded across installations. Each
installation knows n in advance. One word of n mode-operand pairs
sets the program. Its western preparation is independent of the
initial accumulator. For the two initial accumulator choices only
one cell of the entire row changes. All operation boundaries, read
sites and the first possible alarm time depend only on n.

## What to observe

Watch site 2 from tick zero for two consecutive zeros. The first
pair ends at the first missing high of an eleven-tick oscillator.
A second detector sees its first spatial 0011 at sites −2 through 1
exactly one tick later. On a low result the oscillator continues
unchanged forever and neither event occurs. The two dates are

```text
D = 65n + 4
A = 32D + 180 + ((54 − 71D − 180) mod 143)
first completed 00 at site 2 = D + 2A − 3
first spatial 0011           = D + 2A − 2
```

[The stationary theorem](../../../Rule30/PentaSpliceBellInstall.lean) and
[the spatial theorem](../../../Rule30/PentaSpliceBellPairs.lean) prove these
outcomes for every program, including the empty program. No clock
or command information is needed to operate either detector.

## The four-tick adapter

Put the initial packet at origin `B = A + 27n − 3`. After n
operations, the origin is A−3. Its eight cells hold 50 plus 128
times the answer d, with low bits on the west. The seven low
packet bits open a four-tick path from cell 7 to cell 3. Choose
cell −1 low. The last bit reaches cell 3 unchanged, independently
of the eastern continuation.

[The adapter](../../../Rule30/PentaSpliceBellGate.lean) uses the same
terminal western wall in every case. Apply Flare's `Pin.install` to
the constant example with packet 50 at time 4, site 3. Through
site 6 the terminal row is identical to that example for either
answer. At tick 4 every cell strictly west of 3 therefore matches
the Flare aperture. The program loader takes this fixed wall as its
terminal argument. The preparation never requests the result or
any evolving register history.

[The binary encoding](../../../Rule30/PentaSpliceBellCode.lean) starts at
site 13, with a fixed 143-periodic western exterior and zero eastern
exterior. Its input is the initial accumulator followed by the
mode-operand pairs. The finite part has between 2107n+300 and
2107n+442 cells. The [copy theorem](../../../Rule30/PentaSpliceBellInstall.lean)
preserves the whole original 92n-cell Splice program and register.
The additional western cells can depend on the program. The
physical result also holds with arbitrary cells east of the register.

## Exact cyclic tag simulation

For one command pair with mode p, operand b and current register d,
let `F(d)` be b OR d if p is one, and NOR otherwise. The current
source tape is `[d,!d]`. The two appendants are

| Phase | Appendant |
| --- | --- |
| 2k | [F(1), !F(1)] |
| 2k+1 | [F(0), !F(0)] |

Only the high head appends. [Tag.produces](../../../Rule30/PentaSpliceBellPairs.lean)
identifies the exact positive command producing the next pair.
The final two phases append the empty word and then the word
consisting of 2n+1 zeros followed by a one. A high final register
empties the tape at command count 2n+2, with every earlier command
live. A low final register enters the fixed word cycle. In this
cycle the terminal one regenerates the whole word.

Let `a = B − 27k`. Each k from 0 through n has literal reads at
`(65k, a+7)` for d and `(65k+1, a+6)` for !d. The latter follows
from the low packet bits by one Rule 30 step. At k below n the
operand is at a−1 on tick 65k. Thirteen ticks later the mode is at
a−17, and the OR bit appears at a−4 as the high bit of the next
19-bit command. The following register appears at a−20 on tick
65k+65.

[Tag.simulation](../../../Rule30/PentaSpliceBellSimulation.lean) uses the
repository's `Simulation` structure. Each operation is split into
one tick and 64 ticks. Every intervening row excludes the fixed
spatial detector. The [relation](../../../Rule30/PentaSpliceBellRelation.lean)
keeps an explicit source phase even in the rejecting cycle, with
the prescribed repeated zeros and terminal one read at low and high
phases of the quiet clock. This last phase convention represents
the fixed rejecting word only. It supplies no further evolving
program control.

## Which generated commands matter

The standard orbit has no interventions. As a separate diagnostic,
choose any subset of operations and toggle exactly the generated
high instruction bit at those spacetime points. [Bell.generated](../../../Rule30/PentaSpliceBellRun.lean)
tracks the register and the unchanged mode and operand readings.
Every selected toggle interchanges OR and NOR for the state update
at that step. The same edited orbit supplies all the literal heads
of this modified tag computation. [Bell.receive](../../../Rule30/PentaSpliceBellHistory.lean)
and [Tag.diagnostic](../../../Rule30/PentaSpliceBellSimulation.lean) give its
entire stationary verdict including all observations before and
between edits.

[Tag.tuning](../../../Rule30/PentaSpliceBellPairs.lean) proves that one
generated-command toggle always reverses both next heads. Its
effect reaches the stationary decision **exactly when every later
operand is low**. Thus one generated instruction can matter through
arbitrarily many intervening updates. A later high operand erases
the distinction.

This is a family of finite programs with a one-bit accumulator.
Each program has its own cyclic table and a selected terminal
opening. The result leaves open repeated stationary admission from
a single indefinitely running program with no length chosen ahead.

## Replay

```sh
make preload_fast orbit_fast
lake build Rule30.PentaSpliceBellPairs
python -m research penta_splice_bell 00 10 11 00 --all
python -m unittest discover -s tests -p test_penta_splice_bell.py -v
```

The runner builds the western tape before selecting the initial
register. It checks both packet readings, generated
commands, all literal tag heads through the terminal pair, aperture
and both first-hit scans. The example tries all 16 subsets of the
four generated commands on both initial registers. Lean supplies
the infinite quiet verdicts.
