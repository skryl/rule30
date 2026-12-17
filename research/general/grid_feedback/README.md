# A generated bit chooses where a fresh input acts

Place five ordinary bits $x,y,z,r,v$ in consecutive cells of the initial row. A 22-bit program chooses **any function $H$ of the first three**. Watch site 1 during the ensuing Rule 30 evolution.

| Tick | Site 1 | Site 3 |
| --- | --- | --- |
| 71 | $x$ | — |
| 73 | $A=z\oplus(x\land y)$ | $x$ |
| 75 | $H(x,y,z)\oplus(r\land A)\oplus v$ | $A$ |

With $r=v=0$ the last reading is exactly $H(x,y,z)$. With $r=1$ it also incorporates the preceding result $A$. No extra input between ticks 71 and 75 is needed.

There is a second use of each generated bit. It decides whether the next fresh input changes **the result or the control of the following write**. The decision first uses $x$, then $A$. Both choices occur at fixed sites and times. The [program theorem](../../../Rule30/GridFeedbackProgram.lean) proves the table and both choices on the same orbit.

## What is a write control?

Let $X_i$ denote the current bit at site $i$. Two ordinary ticks later, site 1 reads

$$
X_{-1}\oplus\big((X_2\lor X_3)\land(X_1\oplus\neg X_0)\big).
$$

Call site 1 the register and $E=X_2\lor X_3$ the enable bit. When $E=1$, flipping only the register in a diagnostic copy of the current row reverses its next result. When $E=0$, that next result equals $X_{-1}$ regardless of the old register. The enable bit can be read directly on the unedited row.

Now compare two ordinary **initial** rows differing only in $y$, or only in $r$. The [two experiments](../../../Rule30/GridFeedbackDispatch.lean) follow the same rule.

| Input flipped | Selector | Tick observed | Register changes iff | Enable changes iff |
| --- | --- | --- | --- | --- |
| $y$ | $x$ | 73 | $x=1$ | $x=0$ |
| $r$ | $A$ | 75 | $A=1$ | $A=0$ |

In both cases the selector is present at site 3 at the observed tick. Site 2 changes on that tick and again on the following tick. To see why that last change is inevitable, expand the next site-2 value as $X_1\oplus E$. Exactly one of the two terms changes.

The isolated-cell diagnostics give a separate check. The first link from 71 to 73 always responds to a flip of site 1. The link from 73 to 75 responds exactly when $x\lor y$ is true. An ordinary change to the initial tape can affect neighboring cells as well, so these tests answer different questions.

### A small example

Take three-bit parity, function number `0x96`. At input `01110`, $x=0$ and $A=1$. Flipping $y$ leaves the register unchanged at 73 and switches the enable. Flipping $r$ instead changes the register at 75 and leaves that enable high.

| Input | Register at 73 | Enable at 73 | Register at 75 | Enable at 75 |
| --- | --- | --- | --- | --- |
| `01110` | 1 | 1 | 1 | 1 |
| `00110` | 1 | 0 | 0 | 1 |
| `01100` | 1 | 1 | 0 | 1 |

## Initial layout

Start with a one at every multiple of seven and zeros elsewhere. A **toggle** reverses the background bit at its site. A **raw input** specifies the actual cell value, even at a site where the background is high.

| Sites, east to west | Contents |
| --- | --- |
| $-5$ | A marker toggle |
| $-6$ through $-9$ | Four zero toggles |
| $-10$ through $-47$ | Fixed toggles `10110111011010100000000001011100110010` |
| $-48$ through $-69$ | The 22 program toggles |
| $-70$ through $-74$ | Raw inputs $x,y,z,r,v$ |
| $-75,-76,\ldots$ | Arbitrary further toggles |

All other positions retain the background. The first raw input is at a background one, so its toggle equals $\neg x$. The [layout proof](../../../Rule30/GridFeedbackLayout.lean) checks that changing the program changes only the 22 indicated cells and changing one input changes only its own cell.

Bit $x+2y+4z$ of the function number is $H(x,y,z)$. The [certificate](../../../Rule30/GridFeedbackChain.lean) gives one word for each function. The Lean kernel [checks all 8,192 cases](../../../Rule30/GridFeedbackCheck.lean) in parallel. The fresh tape beyond the five arguments is unrestricted. The cones for the table do not reach it.

As a useful specialization, choose any two-input function $g$ and program $H(x,y,z)=A\land g(x,y)$. The final result becomes $v\oplus(A\land(r\oplus g(x,y)))$. Thus an arbitrary binary condition on the original inputs changes how the generated product is used.

## Continuing the computation

The [general feedback equations](TURNS.md) hold for every subsequent two-tick turn. At arbitrarily late turns the control can still distinguish [arbitrarily large records](MEMORY.md) on the same initial tape. This is a bound on the information needed to predict a physical decision. It supplies neither a universal compiler nor a halting convention.

The clean copy of each selector at site 3 has a limit. At tick 77, compare site 3 with the register at 75. For every fixed $H,z,v$ and further tape, **exactly three of the eight settings of $x,y,r$** give the complemented bit. The simple uncomplemented rule in the first table cannot continue for all inputs. The more general rule allows that polarity change.

## Reproduce the results

Run from the repository root.

```sh
python -m research.general.grid_feedback.grid_feedback --key 0x96 --bits 01110
python -m research.general.grid_feedback.grid_feedback --check
python -m research.general.grid_feedback.grid_feedback_search --all
python -m unittest discover -s tests/python/general -p test_grid_feedback.py -v
lake build Rule30.GridFeedbackCapacity
```

The [replay](grid_feedback.py) also covers all 4,194,304 combinations of a four-input library, its assignments and two fresh digits. The [standalone search](grid_feedback_search.py) uses only the fixed initial segment, then enumerates all $2^{22}$ programs. For this layout and these checks it found 1,792 valid programs covering all 256 functions. That count is an experimental result. The Lean proof requires just one verified program per function. The [tests](../../../tests/python/general/test_grid_feedback.py) include every stored program, isolated interventions, later control counts and comparisons on long tapes.
