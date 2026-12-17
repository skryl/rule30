# A 28-tick stored-target machine

Supply any finite list of pairs `bd` and one initial operand x. One
Rule 30 row computes **d XOR (x AND b)** every 28 ticks. The result
becomes the next operand. After the finite list, every new control
and target is 1. That gives a genuine change on the target ray at
every other write, forever.

The same periodic left background and blank right background work
for every input and program length. An empty list is allowed. The
initial operand is the single cell at −2. The machine has one bit
of running state and a predetermined program. It does not support
arbitrary return addresses or universal computation.

## Replay

```sh
python -m research mini 10110110 --count 10 --initial 1
python -m research mini 10110110 --count 10 --initial 1 --change 4 1
python -m research mini '' --count 10
python -m unittest discover -s tests -p test_mini.py
```

Each pair gives a control followed by a stored target. The second
command changes only the site written by stage 4 at tick 122. This
reverses every subsequent operand and target. The third command
starts immediately on the infinite supply.

At stage k set `t = 28k` and `j = −2 − 12k`.

| Tick | Site | Raw bit |
|---|---|---|
| t | j | Operand x |
| t + 1 | j − 2 | Control b |
| t + 7 | j − 7 | d XOR b |
| t + 9 | j − 5 | Stored d |
| t + 10 | j − 4 | Written target z |
| t + 28 | j − 12 | New operand z |

The three middle observations at offsets 7, 9 and 10 share one
right-moving ray. Choose two programs differing only in the target
of one record. At offset 9 of that record, the entire rows agree
except at the target. In a separate comparison, changing only the
newly written site at offset 10 substitutes the new operand in all
remaining computation. These are the theorems `replacement` and
`changed`. The unmodified computation uses no changes.

## The moving word and the two backgrounds

A record occupies 20 diagonal digits. The first seven are
`3012102` for control zero and `3202332` for control one, with
the leading digit changed from 3 to 2 for a zero operand. The next
thirteen encode the target and the relay. Two inverse scans preload
the target, a third scan updates it, and five more scans deliver
the next input. The first three scans take ten physical ticks and
the last five take eighteen.

For the all-11 supply, let R be the prepared row with operand 1.
Use H for one Rule 30 tick in coordinates moving right one site.

```text
H^28(R)[i] = R[i+40]    for i ≤ −44
```

The initial 46 cells, from −43 through 2, are packed as
`0x1396e9da1178` with the leftmost cell in the least significant bit.
Each successive bit farther left is uniquely determined by the
displayed return and Rule 30 left permutivity. The left tail from
site −25686 down has period 11510. The uncut stock S satisfies

```text
H(S)[i] = S[i+9045]
```

The Python function `witness()` reconstructs the stock and the
initial patch. The Lean kernel checks the packed equations across
both joins and proves equality with the infinite diagonal construction.
A synchronizing word `0010` in every 131 consecutive cells of every
stock phase forces compatible inverse continuations. This gives the
following bound for a program of m records, independently of x.

* All sites at or above 2 are blank.
* All sites at or below −25686 − 3696m equal the same S.

The replay builds exactly the required prefix, then runs ordinary
Rule 30. There is no ring boundary.

## Lean entry points

Import `Rule30.MiniLoad`. The namespace is
`Rule30.Diagonal.Packets.Mini`.

| Module | Result |
|---|---|
| [MiniBlocks](../../../Rule30/MiniBlocks.lean) | Finite prefix tables |
| [MiniPulse](../../../Rule30/MiniPulse.lean) | Transfer for all four written digit pairs |
| [MiniStep](../../../Rule30/MiniStep.lean) | The old value, update and continuation |
| [MiniRun](../../../Rule30/MiniRun.lean) | A single orbit with infinitely many records |
| [MiniWitness](../../../Rule30/MiniWitness.lean) | The finite spatial witness |
| [MiniStock](../../../Rule30/MiniStock.lean) | Translated returns on the infinite row |
| [MiniSeal](../../../Rule30/MiniSeal.lean) | Equality of the two constructions |
| [MiniRotate](../../../Rule30/MiniRotate.lean) | Rotation and synchronization |
| [MiniSupport](../../../Rule30/MiniSupport.lean) | Common periodic tails and a single input site |
| [MiniPhysical](../../../Rule30/MiniPhysical.lean) | The six physical readings |
| [MiniChange](../../../Rule30/MiniChange.lean) | Continuation after one output substitution |
| [MiniLoad](../../../Rule30/MiniLoad.lean) | Localization of a program change |
