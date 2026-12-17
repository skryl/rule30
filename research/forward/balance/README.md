# Programmable registers with three returning bits

Each visit to a register writes A, uses the new A and a stored bit B
to change C, then reads that result into a fourth site. **All three
final bits return at the next load.** On every visit the physical
computation recovers B from two earlier operands. Both operands
change between visits. Their XOR stays fixed.

B controls either the direction of a two-bit count or whether to
toggle C. The distance to the next level determines which operation
is available. A finite initial patch can set any number of registers
to independent starting triples. The same patch supports further
operations at unbounded distances.

[Physical theorem](../../../Rule30/ForwardBalance.lean) ·
[Return law](../../../Rule30/ForwardBalanceRun.lean) ·
[Bank compiler](../../../Rule30/ForwardBalanceBank.lean) ·
[Replay](forward_balance.py)

## A direct example

Ray j is physical site t−j at tick t. Set Y = 1 and Q = 1 in the
38-cell [controller](../../../Rule30/ForwardReachRoot.lean). Use three
adjacent rays 39, 40, 41 as A, B, C. Set the initial bits there to
give 000 at the first load. Read these rays at the listed offsets
after each multiple of 262,144 ticks.

| Visit | AB at +1 | Load +338 | Write +348 | Test +491 | D toggles +492 | Finish +538 | Final A + 2C |
| ---: | --- | --- | --- | --- | --- | --- | ---: |
| 0 | 10 | 000 | 100 | 101 | yes | 101 | 3 |
| 1 | 01 | 101 | 001 | 001 | yes | 001 | 2 |
| 2 | 10 | 001 | 101 | 100 | no | 100 | 1 |
| 3 | 01 | 100 | 000 | 000 | no | 000 | 0 |
| 4 | 10 | 000 | 100 | 101 | yes | 101 | 3 |

D is ray 42. The first visit writes A = 1, which flips C at the
test. That 1 toggles D on the next tick. The register returns as
101, so the next visit writes A = 0 and leaves C alone at the test.
With 010 at the first load the same dates give final counts
1, 2, 3, 0, 1. These short-distance examples use a separate search.
The uniform infinite proof uses much larger distances.

## The operation

At a load let a, b, c denote three literal bits. The subsequent
samples on the same rays obey

```text
Write    A′ = NOT a,   B′ = b,   C′ = c
Test     A′,           b,        T  = c XOR (A′ AND NOT b)
+1 tick  D′ = D XOR (T OR b)
Finish   A′,           b,        C″ = c XOR (NOT b XOR (μ AND a))
Reload   A′,           b,        C″
```

The third bit at finish may differ from T. D is a response site.
It need not retain its value. A, B and C can also change between
samples. The reload equals the preceding finish on all three rays
for every visit, including after arbitrary initialization.

| Fixed class | B = 0 | B = 1 |
| --- | --- | --- |
| μ = 0 | Toggle C | Hold C |
| μ = 1 | Subtract 1 from A + 2C modulo 4 | Add 1 to A + 2C modulo 4 |

A always toggles. The [early operand proof](../../../Rule30/ForwardBalanceLoad.lean)
gives a date at launch or one tick later when the two raw inputs on
A and B yield the loaded B by XOR with a fixed bias.

The following comparisons use separate copies. No edits are made
during an autonomous run.

* Flip only Q at launch. A and B load as before, then B toggles
  in place of A.
* Flip A at the write. This reverses the test result exactly when
  B is low. Flip B there and the test result reverses exactly when
  the written A is high.
* Flip only B at a load. On every future visit A agrees with its
  original value and B has the opposite value. The decision to
  change C from load to finish reverses on every visit.

## Why such sites keep occurring

Start from the [return levels](../carry/README.md) of one 38-cell
program. For period P = 2^(12840+i), let s be the first changed
ray after P ticks. Through ray s−1 the prefix returns. The bit at
s inverts. Let u be the first changed ray for period 2P.

For any fixed driving prefix, every two ticks act on the next
three bits by an [affine triangular permutation](../../../Rule30/ForwardBalanceCore.lean).
The two quadratic terms in the third bit cancel. Composing pairs
preserves this form. Every such permutation raised to the fourth
power is the identity. Thus the first changed ray for 4P lies at
least three places beyond s. At one of P and 2P the gap to the
next first change is at least two. [Choose](../../../Rule30/ForwardBalanceLevels.lean)
that period, renaming its first changed ray s and the next one u.

At contact, before the incoming signal reaches A on ray s, the
return on rays s, s+1, s+2 has the form

```text
A ↦ NOT A
B ↦ B XOR α
C ↦ C XOR (β AND A) XOR (γ AND B) XOR ν
```

Applying it twice changes only C, by μ = β XOR (α AND γ).
So μ = 1 exactly when u = s+2. The 16 possibilities for the four
coefficients combine with 32 incoming phases. For each combination
a [verified schedule](../../../Rule30/ForwardBalanceTableA.lean) gives
four dates through at most 1,539 ticks after contact. It checks
all raw assignments and both commands, including exact equality
between finish and the load after the return map.

The theorem `growing` gives such operations arbitrarily far out
on one orbit. At each positive launch the controller has just
written Q = 1 on ray 8 while preserving Y. The theorem `machine`
also allows a finite list of independent initial triples. The
compiler chooses one station beyond the previous front, sets its
three initial bits by inverting the desired load and adds a fresh
front. Every earlier triple keeps its entire trajectory. The
compiled finite row still gives operations beyond any chosen index.

## Verification

```sh
lake build Rule30.ForwardBalance
make orbit_fast
python3 -m research forward_balance --data 000 --native
python3 -m research forward_balance --data 010 --native
python3 -m research forward_balance --y 0 --data 101 --native
python3 -m research forward_balance --far 3 --mode 12 --data 001 --native
python3 -m unittest discover -s tests -p test_forward_balance.py
g++ -std=c++17 -O3 -march=native tests/native/forward_balance_replay.cpp -o /tmp/balance
/tmp/balance
```

Python regenerates all 512 schedules by searching the actual
trajectories. The independent C++ replay takes the dates from
Lean and checks them by evolving full prefixes for both controller
inputs, both commands and all 16 settings of ABCD. It also checks
400 visits at ten short-period stations. The `--native` option
uses physical windows in `orbit_fast` for the first operation.
The long-distance replay takes the return coefficients as a case
parameter. Only the short runs simulate whole return intervals.

**Remaining gap.** A loaded program bit stays fixed across visits.
The two arithmetic classes are determined by gaps. The compiler
does not select those gaps or prove that both classes occur
infinitely often. The unbounded family of stations lacks a general
mechanism for instructions to choose and rewrite a register.
Universality remains open.
