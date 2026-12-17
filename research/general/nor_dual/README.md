# Simultaneous command updates with a computed selector

A physical NOR answer determines which of two commands toggles.
Both updated commands enter NOR gates **on the same tick**.
One command also participates in a nonlinear computation with
the selector. This result is passed through a programmed Boolean
gate, which supplies the next selector. The operation repeats
indefinitely on one Rule 30 orbit.

In the ordinary run both commands start low. In a diagnostic copy
they can be set to arbitrary independent values at the start of
every update. The gates, timing and entire remaining program still
work, even with independent changes to both source answers as well.

## Replay

```sh
python -m research nor_dual 11 --extra 4
python -m research nor_dual 11 --extra 4 --flip 1 b
python -m research nor_dual 11 --extra 4 --flip 1 z
python -m unittest discover -s tests -p 'test_nor_dual.py'
lake build Rule30.NorContinue
```

These commands run the ordinary orbit, then two one-cell changes.
In the first copy, change a computed selector. In the second, change
just the left command. Both changes redirect every subsequent update
in this example.

| Stage | Tick | Ordinary new pair | Changed selector | Changed left command |
| --- | --- | --- | --- | --- |
| 0 | 0 | 10 | 10 | 10 |
| 1 | 624 | 01 | 10 | 00 |
| 2 | 1248 | 10 | 01 | 01 |
| 3 | 1872 | 01 | 10 | 10 |
| 4 | 2496 | 10 | 01 | 01 |
| 5 | 3120 | 01 | 10 | 10 |

## Layout

Use the [456-site packets](../../forward/overview/README.md). The first packet of each
stage is Hold. The second packet specifies a Boolean gate $f$ and
its external argument $u$. The default gate is NAND. A finite
program of $n$ stages uses $912n$ cells immediately left of the
four-site register. The far left repeats Flip then Hold in increasing
site order. The right exterior is blank. Each extra stage therefore
applies NOT.

For stage $k$, use $t=624k$ and $j=-288k$. The right and left
command addresses in the frame moving right are $R=-912k-306$ and
$L=-912k-320$. At tick $v$, address $i$ is physical site $i+v$.

| Tick | Physical site | Reading |
| --- | --- | --- |
| $t$ | $j$ | Incoming bit $x$ followed by 001 |
| $t+10$ | $j-4$ | First NOR answer $a=x$ |
| $t+37$ | $j-18$ | Second NOR answer $b=a$ |
| $t+210$ | $j-96,j-110$ | Initial commands $y,z$, normally 00 |
| $t+215$ | $j-91,j-105$ | New commands $y\oplus\neg b,z\oplus b$ |
| $t+216$ | $j-91,j-105$ | NOR answers $y\oplus b,\neg(z\oplus b)$ |
| $t+312$ | $j-144$ | $b\land\neg z$ followed by 001 |
| $t+624$ | $j-288$ | $f(b\land\neg z,u)$ followed by 001 |

The first two answers follow the [NOR chain](../nor_chain/README.md).
The NOR gates at $t+215$ use a marker 1 on the left and operand
0 on the right. Their answers are written at addresses $R-1,L-1$.
The commands themselves stay at $R,L$ during the update. The
selector chooses exactly one of the two commands to toggle for
all four possible old pairs. For a high selector, changing only
the left command changes the operand of the programmed gate.
Changing only the right command changes its NOR answer and leaves
that operand alone.

The theorem `forever` covers a single physical change on the NOT
tail. Change the computed selector at relative tick 37, or the
left command on a high-selector pass at relative tick 210.
Every later pair still begins as 00 and the choice is exchanged
forever. The theorem concerns an ordinary Rule 30 evolution after
that one change. For arbitrary programs `Machine.route` and
`Machine.repeatable` give the formula including any continuing
sequence of changes.

## Simultaneous returns

Choose $K(0)=0$ and $K(n+1)=K(n)+2^{515+912K(n)}$. At tick
$624K(n)+210$ all pairs belonging to stages $K(i)$ for $i\le n$
are present on their original addresses. All are updated together
and read by their original NOR gates five ticks later. The full
suffix from the earliest required marker returns. This statement
also holds when both answers and both target bits are changed
independently at every stage.

The common clock grows too fast for direct replay. The operation
uses a fresh pair at every stage. The returning gates have no
demonstrated path back into the active computation. A single
bit is carried between stages. The result does not establish an
unbounded writable tape or universality.

## Lean proofs

The four files use namespace `Rule30.NorDual`.

| File | Main results |
| --- | --- |
| [NorDual](../../../Rule30/NorDual.lean) | `slots`, `read`, `answers`, `complete` |
| [NorSelect](../../../Rule30/NorSelect.lean) | `Machine.route`, `Machine.repeatable`, `autonomous` |
| [NorRetain](../../../Rule30/NorRetain.lean) | `Machine.returned`, `Machine.simultaneous`, `growing` |
| [NorContinue](../../../Rule30/NorContinue.lean) | `periodic`, `tails`, `altered`, `forever` |
