# A four-input program followed by two more writes

Choose any Boolean function $F$ of four bits. A 39-bit program for $F$ works on all 16 data assignments and every continuation of the tape. **Site 1 gives the result at tick 49. The same cell uses it at tick 51, then uses the new result at tick 53.** Both updates pass a direct test of dependence on the preceding result.

The [Lean theorem](../../../Rule30/GridLogicCascade.lean) covers all 65,536 functions, including constants. Its namespace is `Rule30.Grid.Logic`. The program depends on the selected function alone. All cells evolve under ordinary Rule 30 after installation.

## What goes on the tape?

Begin with a one at each multiple of seven and zeros elsewhere. Write a bit by **toggling** the underlying cell if the bit is one. This is the distance-zero [GridWire packet](../grid_wire/README.md). Read the following list from east to west.

| Initial sites | Toggles |
| --- | --- |
| $-5$ | A one marking the start |
| $-6,-7,-8,-9$ | The data bits $b,c,d,u$ |
| $-10$ through $-48$ | The 39 chosen program bits |
| $-49$ | One common spacer toggle, leaving this site low |
| $-50,-51,-52,\ldots$ | Fresh bits $q,r,v,\ldots$ |

All remaining cells retain the original background. In particular, a finite tape padded with zero toggles gives a finite disturbance of that single periodic background. At the first three fresh positions the background is low, so $q,r,v$ are also the actual initial cell values.

Use assignment number $s=b+2c+4d+8u$. Bit $s$ of the 16-bit function number $k$ is $F(s)$. For example, parity has number `0x6996`. The [replay](grid_logic.py) prints the program and spacer together in the order shown above.

## Three readings of one cell

Write $Y_t$ for the value at site 1. For each function and assignment, there are four fixed bits $B,\alpha,\beta,\gamma$ such that **every** continuation satisfies

$$
\begin{aligned}
Y_{49} &= F(s),\\
Y_{51} &= Y_{49}\oplus B\oplus q,\\
Y_{53} &= v\oplus\gamma\oplus
       ((Y_{51}\oplus\alpha)\land(r\oplus\beta)).
\end{aligned}
$$

These polarities describe the evolution and need no extra tape positions. They may depend on the function and the original data. The first fresh bit can reverse $Y_{51}$. The next two are free, so [all eight triples](../../../Rule30/GridLogicSource.lean) $(Y_{51},r,v)$ occur for each fixed assignment, even if the rest of the tape has already been chosen.

The last equation is nonlinear in $(Y_{51},r)$. For one setting of $r$, changing $q$ preserves the last reading. For the other setting, changing $q$ reverses it. This is a comparison of ordinary runs with different initial tapes.

## Did the cell itself matter?

An independent diagnostic starts from an actual row, flips **only site 1**, then evolves both versions for two ticks. Let $x_i$ be the original row. Direct expansion of Rule 30 gives the [two-tick identity](../../../Rule30/GridLogicTwoStep.lean)

$$
Y_{t+2}=
\begin{cases}
x_1\oplus x_{-1}\oplus\neg x_0 & \text{if } x_2\lor x_3,\\
x_{-1} & \text{otherwise}.
\end{cases}
$$

A flip of $x_1$ changes the next reading exactly when site 2 or 3 is high. The [program certificate](../../../Rule30/GridLogicTwice.lean) makes that test succeed at **both** 49 and 51. The same two-tick operation therefore uses the preceding physical result each time. Its other operand, $x_{-1}\oplus\neg x_0$, changes when we toggle $q$ on the first turn or $v$ on the second. The [entry proof](../../../Rule30/GridLogicActive.lean) shows that each of these changes preserves the incoming result and the test on its own turn.

Why can $Y_{53}$ ignore a change to $q$ if the cell at tick 51 always matters? Changing the initial tape can also change nearby cells, including the other operand. The single-cell diagnostic holds every neighbor fixed. It makes no changes to the computations in the three displayed equations.

### Which effects last four ticks?

A flip at tick 49 can reach site 1 at tick 53 by several routes. Their effects can cancel. For every fixed program, assignment and continuation after $q,r$, at least two of the four pairs $(q,r)$ give a response to that original flip. From any pair that fails, changing one digit suffices. The [proof](../../../Rule30/GridLogicReach.lean) checks the nine-cell neighborhood governing the four ticks.

For example, use parity on assignment 7. Keep $v=0$. Each line below has both two-tick responses, but only two show a four-tick response.

| $qr$ | $Y_{49}$ | $Y_{51}$ | $Y_{53}$ | Flip at 49 changes 53 | Flip at 53 changes 55 |
| --- | --- | --- | --- | --- | --- |
| 00 | 1 | 0 | 0 | Yes | No |
| 01 | 1 | 0 | 1 | No | Yes |
| 10 | 1 | 1 | 0 | No | Yes |
| 11 | 1 | 1 | 0 | Yes | Yes |

The last column illustrates an exact limit. **Precisely three of the four pairs** allow another two-tick link at tick 53. By then $q$ can toggle site 3 and $r$ can toggle site 2 without affecting site 3. One pair necessarily leaves both low. This argument applies to any program with the same two free positions. It rules out guaranteeing a third identical link for every tape. It leaves open a different spacing or encoding.

## Replay and proof

Run from the repository root.

```sh
python -m research.general.grid_logic.grid_logic --mode twice --key 0x6996 --assignment 7 --tail 110
python -m research.general.grid_logic.grid_logic --check
python -m unittest discover -s tests/python/general -p test_grid_logic.py -v
lake build Rule30.GridLogicCascade
```

The first command reports the actual sites and the outcomes of isolated flips after one, two and four ticks. The second replays the [stored programs](../../../Rule30/GridLogicTwiceCode.lean) and the six [other libraries](PROGRAMS.md), covering 13,635,840 input combinations. The [tests](../../../tests/python/general/test_grid_logic.py) compare packed calculations with scalar cones and an independent [diagonal search](grid_logic_search.py).

The construction establishes a fixed-time computation with genuine reuse. It supplies a finite program for a four-input table and two further operations. It does not compile an arbitrary circuit, provide unlimited directly connected two-tick writes, or turn a late reading into a halting signal.
