# Choosing a program and checking its cells

The [main construction](README.md) uses the `twice` library. Other programs put the same function in earlier readings, use it as a control, or give immediate access to fresh, uncomplemented operands. Choose a single row of the table for an experiment. These are different initial tapes.

All modes start with the marker at $-5$ and four data positions at $-6$ through $-9$. Set unused data positions to zero toggles. The width counts all positions after the data through the last fixed toggle. Write $q,r,v,\ldots$ for the free toggles that immediately follow the program.

| Replay mode | Data bits | Width | Guarantee |
| --- | --- | --- | --- |
| [output](../../../Rule30/GridLogicOutput.lean) | 4 | 23 | Site 1 equals $F$ at tick 33, the eighth three-tick update after tick 9. |
| [address](../../../Rule30/GridLogicAddress.lean) | 4 | 22 | $F$ selects a control input to a real operation. Site 3 equals $\neg F$ at tick 34. |
| [guard](../../../Rule30/GridLogicGuard.lean) | 4 | 38 | At tick 48 sites 1 and 2 hold $F,0$. The next reading XORs $F$ with site 0. |
| [literal](../../../Rule30/GridLogicLiteral.lean) | 4 | 38 | At ticks 48 and 49 site 1 holds $F$ and $F\oplus q$. The two-tick product follows at 51. |
| [twin](../../../Rule30/GridLogicRepeat.lean) | 2 | 29 | At 39, 40 and 41 the readings are $F$, $F\oplus q$, $F\oplus q\oplus r$. Both immediate links pass the isolated-flip test. |
| [three](../../../Rule30/GridLogicThree.lean) | 3 | 38 | At 48 and 49 the readings are $F$, $F\oplus q$. At 50 the second result is XORed with site 0 of the previous row. Both immediate links pass. |
| [twice](../../../Rule30/GridLogicCascade.lean) | 4 | 40 | At 49, 51 and 53 site 1 holds $F$, a fresh XOR, and a product with fixed polarities. Both two-tick links pass. |

The [choice theorems](../../../Rule30/GridLogicChoose.lean) take a function as input. They turn it into an integer by setting bit $s$ to $F(s)$. A single chosen program then handles every assignment $s$. In replay mode `twin`, key 8 is AND and key 6 is XOR.

## What the control input does

The [three-tick operation](../grid_product/GATES.md) either uses or ignores the result already at site 1. Its local control bit is called `keep`. The `address` program makes one particular fresh toggle, $v$, reverse `keep` exactly when $F$ is true. This compares two unedited runs differing only at the initial position of $v$. They agree on the old result. The choice already exists in the physical neighborhood at tick 33, before the independent reading at tick 34.

The two four-bit programs of width 38 illustrate why ordinary input dependence and an isolated-cell test are separate claims. For `guard`, the old result always affects the next tick. Flipping $q$ toggles the other operand, whose polarity can depend on the data. For `literal`, $q$ itself appears in the formula. Flipping only site 1 at tick 48 changes the next reading on [at least eight assignments](../../../Rule30/GridLogicBound.lean) for every function. On any assignment where that immediate test fails, the same flip changes the reading two ticks later.

## How the timing can change

The binary program leaves site 2 equal to $q$ at tick 41. With $q=0$, the next operation on site 1 lasts one tick and the fresh toggle $v$ can change its operand. With $q=1$, it lasts two ticks and the following toggle can change the operand. The [selection proof](../../../Rule30/GridLogicRepeat.lean) compares ordinary runs. It separately verifies that a flip of the generated result at 41 changes the selected output. A third unconditional one-tick link cannot work on both settings of $q$.

The [continuing chain](../../../Rule30/GridLogicTail.lean) uses that same local timing rule for as many steps as desired after a width-38 program. The cell to the east chooses whether to wait one tick or two. Every chosen step has a physical XOR operand and passes the isolated-flip test. Each new operand can be reversed by a literal digit whose effect first reaches site 1 at the new read time. These adaptive dates describe successive operations in the existing evolution. The two fixed dates following the table in `twice` require no such choice.

## How to find a program

For the `twice` search, index diagonals by their initial site $j$ and define $R_j(t)$ as the cell at $j+t$ on row $t$. The Rule 30 recurrence along these diagonals is

$$
R_j(t+1)=R_j(t)\oplus (R_{j+1}(t)\lor R_{j+2}(t)).
$$

Once the two eastern diagonals are known, a single initial bit determines the next diagonal by cumulative XOR. This permits a westward search. The [Python version](grid_logic_search.py) stores the first 64 ticks for each of 16 assignments and evaluates a short interval of candidate words. The full search used the same recurrence with the assignments split into two batches of eight and shared partial words. The 39 program toggles occur at $-10$ through $-48$. No intermediate reading is written to the initial tape.

1. Evaluate $R_{-47}(49)\lor R_{-46}(49)$ on all assignments. Reject the candidate if any assignment gives zero.
2. Set $R_{-49}(0)=0$ for the common spacer. Reject if $R_{-49}(51)\lor R_{-48}(51)$ vanishes on any assignment.
3. Read the sixteen values $R_{-48}(49)$ as a function number. Retain one word per function.

```sh
python -m research.general.grid_logic.grid_logic_search --start 0 --count 8192
```

The default short search gives two examples. The published witnesses save the expense of enumerating billions of partial words. There is no claim that these are the shortest possible programs.

## How to check a certificate

Each hexadecimal line of a certificate represents one initial position. Its bit $k$ is the toggle for function $k$. The line number is the offset from site $-10$ towards the west. Missing high offsets within the declared width have zero toggles.

For a fixed data assignment, [the cone calculation](../../../Rule30/GridLogicCone.lean) evolves many programs side by side. Each lane of a packed integer is one ordinary Rule 30 evolution. The [extraction proof](../../../Rule30/GridLogicSlice.lean) identifies each lane at a requested site, and the Lean kernel checks the packed truth tables. The cone for the `twice` checks ends at $-49$ on the west. It never sees the fresh tape, which starts at $-50$. [The gate proofs](../../../Rule30/GridLogicSource.lean) then account for those fresh inputs analytically.

The [Python replay](grid_logic.py) reads the same starting words and evolves ordinary shrinking cones. It checks all eight values of $(q,r,v)$ for `twice`, including the intermediate interventions, the four-tick responses and the count of available third links. Both checks use the starting words as witnesses. Neither relies on correctness or completeness of the search.
