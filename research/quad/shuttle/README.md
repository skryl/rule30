# A stored decision selects the first writable transfer

One Rule 30 orbit alternates between two physical records. Each
stage sends a bit from home to its record, resets the whole region
to the left of that record, reloads the bit at home and sends it to
a second site. There it controls a NOR. The answer comes back,
becomes the next record and controls the next read.

The stationary example has a 2,270-tick cycle. The left half-line is
fixed and ultimately periodic. Any finite word can occupy the right
half-line. The two stages, their resets and their response to a
changed cell work on every cycle. In one 18-site input format we
also know which *logical* inputs supply the two possible reads in
the first selection.

## What one stored decision does

Home is site 1. The initial right word, with site 1 in the low bit, is

```
145606 XOR P XOR (4106 * Q) XOR (1664 * A) XOR (16384 * B)
```

The four masks have disjoint supports. Sites 1, 4, 11 and 15 read
P, Q, A and B respectively. Each variable can be changed independently
of the other three.

| Tick | Physical observation |
|---:|---|
| 302 | Site 15 now holds P. All sites through 14 have reset. |
| 324 | Site 1 holds P again. |
| 766 | Sites 29 and 30 hold P and (¬P ∧ Q). |
| 767 | Site 29 computes C = ¬(P ∨ Q). |
| 811 | Site 1 gets C. |
| 1,393 | Site 43 records C. All sites through 42 are identical on all 16 inputs. Sites 1,404 and 1,408 hold A and B. |
| 1,459 | Site 1 reloads C. |
| 2,181 | Site 57 holds C and controls the first candidate transfer. |

When C is zero, site 58 supplies A. When C is one, the first NOR
returns zero unconditionally and the second candidate takes B from
site 30. Each selected transfer writes its complemented data to the
other bank.

| Observation | C = 0 | C = 1 |
|---|---|---|
| First writable source | Site 58 at 2,181 | Site 30 at 3,036 |
| First writable NOR | Site 57 at 2,182 holds ¬A | Site 29 at 3,037 holds ¬B |
| Home gets the answer | 2,270 | 3,081 |
| New record | Site 15 at 2,572 | Site 43 at 3,663 |
| Home reloads it | 2,594 | 3,729 |

The same table holds after setting just site 43 at tick 1,393 to
either value of C, for every input. Letting the system run without
an edit gives the NOR choice. Both candidate gates are scheduled.
The stored decision selects the **first writable** transfer. When
the first gate is writable the second gate can also be writable.

There are two different physical tests. Replacing the record at site
43 changes which transfer is first writable. Replacing only the
selected source at its read tick changes the returned answer, the
next record, its reload and whether the next port is writable. These
tests use separate continuations of the orbit. The two distant copies
at tick 1,393 show retention. There is no claim that those particular
copies cause the later local observations.

## The invariant for every stage

Write n and r for positive integers. The stationary record is at
14n + 1 and the NOR's data site is 14r + 2. Relative to the beginning
of the stage, the outward trip takes 162 + 140n ticks. Each of n
return hops shifts 14 sites to the left in 22 ticks. Thus home
reloads its original bit after 162(n + 1) ticks. The second excursion
uses r in place of n, with one extra tick for the NOR. The whole
stage takes 162(n + r + 2) + 1 ticks.

In the example the two pairs (n,r) are (1,2) and (3,4). The costs
are 811 and 1,459 ticks. The Lean fields `bank` and `port` start at
zero, so these pairs are represented by `⟨0,1⟩` and `⟨2,3⟩`.

On every visit let H be the bit at home and D the current raw data
bit at the second excursion's destination. The stage returns
¬(H ∨ D). The entire region through site 14n at the record tick is
fixed by the program. Replacing the record alone supplies either
value of H to the reload and the gate. Independently replacing D
alone changes the next record exactly when H is zero. If H is one
then the next H is zero, so every pair of consecutive stages has
at least one writable transfer.

The complete right word is tracked by `Shuttle.replay`. Nothing is
truncated at the boundary of a bank or cleared by an outside process.
The stride-one version advances home one physical site per stage.
It has writable reads, records and reloads arbitrarily far into the
initially blank region on each single orbit.

The recurring statement concerns the raw operands of each NOR.
The identification with the original A and B has been proved for
the first selection. Later visits need a further invariant to
interpret the growing data word as independently retrievable logical
records. The stationary version uses two fixed addresses. The moving
version advances them on a prescribed schedule. Neither yet provides
general random access or a universality proof.

## Exact detectors and replay

The stationary example has four fixed consecutive-word detectors.
The phase is either zero or 811 modulo 2,270. The last site of the
detector is site 1, with either polarity. The pattern occupies sites
−2,302 through 1. Its first 32 sites distinguish the phase. The Lean
proof checks every offset in a period and rules out spurious reports
through the entire infinite run. In particular the 811-phase report
reads C on its first visit. The selected answer appears at phase zero
on tick 2,270 when C is zero, and at phase 811 on tick 3,081 otherwise.

```sh
python3 -m research quad_shuttle 0010
python3 -m research quad_shuttle 0010 --change 0
python3 -m research quad_shuttle --check
```

The four digits are P, Q, A and B. The replay constructs the required
finite prefix of the fixed controller. From then on it evolves a
single packed Rule 30 row. The check covers all 16 ordinary runs,
all 32 record substitutions and every detector location in the first
two periods of every ordinary run.

## Lean entry points

Import `Rule30.Quad.ShuttleWatch`. The main namespace is
`Rule30.Quad.Shuttle`.

| Theorem | Claim |
|---|---|
| `outward`, `home`, `reload` | Uncoded record and exact return from an arbitrary row satisfying the left controller condition |
| `Ready.reset`, `Ready.restore`, `Ready.commit` | Programmed reset, reload and gate result |
| `Archive.select`, `Listen.data` | Independent single-cell tests of the stored decision and selected data |
| `tail`, `Ready.all`, `stationary`, `expanding` | Fixed periodic tails and indefinite operation |
| `replay`, `Archive.replay` | Exact data word on every ordinary pass and after a record substitution |
| `Mux.launch`, `Mux.clear` | All 16 loads, first NOR, reset and retained copies |
| `Mux.autonomous`, `Mux.select` | First writable source and destination on the ordinary and diagnostic continuations |
| `Mux.timed`, `Mux.first`, `Mux.selected` | Exact reports for all time, first NOR and selected answer |
