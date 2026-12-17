# A shared physical read for every address of a finite table

For every nonempty Boolean table `t` there is a cyclic tag program
and a fixed geometry for all its addresses. At one common Rule 30
tick and one common site the raw cell is exactly `t[i]`. This is
the first generated head on the moving Binary execution. Reading
the generated tape then produces a second queue headed by the same
bit, at a common program phase.

A zero drains the queue. A one sustains it indefinitely. A fixed
spatial `01` at sites 0 and 1 first appears on the common report
date in the zero case and stays absent forever in the one case.
The report may follow the first empty command. The detector needs
no timer, moving probe or decoding.

The construction gives **finite programmable lookup**. Each table
has finitely many addresses, and increasing the address space
increases the program. The scheduled receiver does not find an
unknown future halt of an arbitrary program.

## Addressing and two generated reads

For a table of m bits, define `C(b) = 0 b 0 1 0`, concatenate C
over words and write I for its bitwise complement. Write the
table as `x b y`. The request at address `i = length(x)` is
`C(x) 1`. It contains earlier entries only. In particular, two
tables agreeing strictly before i give exactly the same request.

Each entry contributes five cyclic rules. A high at its first
phase appends a new word V selected by that entry.

| Entry | V |
|---|---|
| 0 | `0011 I(y)` |
| 1 | `1101 I(y)` |

The five appendants in order are `V, ε, 1, ε, 0`. A complete
address block C triggers neither V nor a literal bit. The trailing
one of the request triggers exactly the selected V. This leaves
the fully generated V at command `k = 5i+1`.

The first four symbols of V now run against `ε, 1, ε, 0` and
write `0` on low or `10` on high. Every following complemented
block runs against its own five rules and writes `V 10`. Write
E(y) for the concatenation of these contributions. At the common
phase `F = 5m` the queue is therefore

| Entry | Second generated queue |
|---|---|
| 0 | `0 E(y)` |
| 1 | `10 E(y)` |

There are `L = F+1+length(E(t))` phases in total. At F the rule
appends L ones. The remaining phases append nothing. The low
branch first empties at `F+1+length(E(y))`. On high the new run
of L ones includes a one due at F. This invariant survives every
further consumption and replenishes itself at each return.

## One physical appointment

Let `B` be the Binary body, with `B([])=0` and
`B(b::w)=1+b+2B(w)`. The two identities behind the timing are

```
B(C(x)) + B(I(x)) + 3 = 3 · 2^(5 length(x))
B(I(b y))             = 2 B(V)
```

For Binary age `A(k,w)=2^k (2 B(w)+5)`, they give

```
A(k,V) − A(0,C(x) 1) = 1 + 2 B(I(t))
```

The right side is independent of i. A single phase calibration of
the table's reference clock fixes raw polarity simultaneously at
all potential addresses. Each retained suffix starts from that
common reference advanced by its literal request age. The physical
mount uses the request length to determine which ray to keep and
translates its station to the shared coordinates. The program
header may therefore occupy different positions in different
initial patches. A common patch width covers all of them. The
left period is 533 and the right exterior is blank for all tables.

The instruction shape and strobe period depend only on m.
The literal header length is `5m²+12m+1`. The contact and report
dates can depend on the table. Neither varies by address within it.

A diagnostic flip of the single generated bit on the common date
vetoes every future alarm on low and produces the first alarm at
the usual report date on high. It also excludes every Binary parse
with the old head. No diagnostic edit enters the ordinary execution.

## Evidence

The terminal theorem [programmable](../../../Rule30/CopperGuardBankResult.lean)
quantifies over every `f : Fin m → Bool`. The supporting modules
separate [age arithmetic](../../../Rule30/CopperGuardBank.lean),
[scan execution](../../../Rule30/CopperGuardBankScan.lean),
[regeneration](../../../Rule30/CopperGuardBankSource.lean),
[liveness](../../../Rule30/CopperGuardBankLive.lean),
[calibration](../../../Rule30/CopperGuardBankClock.lean),
[mounting](../../../Rule30/CopperGuardBankBoard.lean),
[physical parsing](../../../Rule30/CopperGuardBankContact.lean),
[report timing](../../../Rule30/CopperGuardBankSchedule.lean),
[fixed exteriors](../../../Rule30/CopperGuardBankEncoding.lean),
[interventions](../../../Rule30/CopperGuardBankEdit.lean),
[simulation](../../../Rule30/CopperGuardBankSim.lean) and
[shape and suffix calibration](../../../Rule30/CopperGuardBankShape.lean).

```sh
lake build Rule30.CopperGuardBankShape
python3 -m unittest discover -s tests -p 'test_copper_guard_bank.py'
c++ -O3 -std=c++17 -march=native native/copper_guard_bank.cpp -o /tmp/bank
python3 -m research copper_guard_bank --native /tmp/bank
```

The source replay covers all 3,586 table/address pairs up to eight
entries. The native replay advances four independent 128-cell moving
suffixes through 68,719,476,736 ordinary ticks each for all tables of
length two. This covers a complete period at the deepest selected tap.
It checks the half-period flip at every strobe of every relevant rank
before reducing the target times modulo those periods. An independent
AVX-512 orbit replay checks the first 2,048 ticks. The separate relay
check uses a 96-tick rewind and two links, with first `01` at offset
330 or none through that point. The long installed relay, the full
periodic exteriors and the all-time conclusions are Lean results.
