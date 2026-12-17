# A physical return from site 85

An ordinary Rule 30 run makes a conditional write at a fixed
station, advances through 51 further vacant groups and a clearing
interval, then returns the stored distinction to the same station.
The first double low at site 0 occurs exactly on the branch where
the cyclic tag tape empties. The live branch keeps **every odd
beat high forever**.

In the concrete pair, all cells through site 84, including the
entire west, agree when the storage comparison begins. Flipping
only site 85 on either branch exchanges the outcomes, including
the first double low on the new positive. There are no edits in
either ordinary execution.

## Tag and physical write

Keep the [Seam](../seam/README.md) program
`(01, 11, 00, 0001)`, starting at phase zero. Omit the final
sentinel. For nonnegative a and d the free bits are

```
0^(2a+1) b 0^(2d+1)
```

Expand each free bit c to c010. There are m=2(a+d)+3 groups.
The first sweep of 4m commands produces one 00 per group, with a
preceding 01 only at the selected group if b=1. On the second
sweep that 01 arrives at phase two and issues 0001. This append
goes behind the remaining 00 pairs. With b=0 the tape first empties
at command age 6m. With b=1 the tape at age 6m+2 is 0001 at phase
zero and issues 0001 every fourth command forever.

Each group supplies twenty temporal bits to the western installer.

```
0111 c111 0111 0111 0111
```

Site 1 and higher initially hold 106, low bit first. At physical
tick 40a+24, sites 0 through 2 are b,0,1. At the next tick,
flipping **only site 1** gives the entire future for the opposite
raw bit. At 40a+40 the four cells starting at site 0 hold 0001 on
the append branch and 0010 on the vacancy branch. The local
output agrees with the issue of the actual second-sweep command.
A final stretch of k high inputs follows these m frames.

## Distant return

The [Probe](../probe/README.md) controller is chosen for the two
possible stored words after those inputs. It is the same for both
branches. The raw temporal bit c above is the sole input choice.
One inversion supplies the initial western patch and alternating
tail. The complete eastern word after the write and clearing
interval is a result of the physical evolution. No later reader
needs to supply the word or intervene.

For a=5, d=25 and k=208, the verified timeline is as follows.

| Quantity | Value |
| --- | ---: |
| Raw tape length | 252 |
| Actual second-sweep issue command, zero based | 275 |
| Empty age or live return age | 378 or 380 |
| Raw contact, one-cell test and output ticks | 224, 225, 240 |
| Last frame ends | 1260 |
| Common western row through site 84 | 1468 |
| First different effective ray symbol | 128 |
| First consecutive zeros, empty branch | 1724 and 1725 |
| First missed odd beat, zero based | 862 |

At tick 1468 the two actual site-85 cells differ. Flip this cell
in the live row and its ray against the original live reference
first splits at depth 128 again. Flip the cell in the empty row and
its first split against that reference moves to depth 142. The
probe has already closed by then. This is why the one-cell
intervention reverses both outcomes despite other differences
farther to the east.

## Scope and verification

The source and physical write theorems allow arbitrary waits a
and d. The return theorem requires a distinguishing depth for
the pair and uses it during compilation. The site-85 example
discharges that condition and proves both interventions. The
installer prepares the two possible stored states to select one
comparison in advance. This covers a single uncertain command
among vacant groups. It leaves open repeated read and rewrite of
an unrestricted queue or a general halting test.

Import [ForwardLoomRecallCase](../../../Rule30/ForwardLoomRecallCase.lean)
for `Rule30.ForwardLoom.Recall`. Theorems `placed`, `exactTime`,
`issue`, `edit`, `held`, `exact`, `stored` and `heartbeat` give the
general results. Theorems `example85`, `exampleHalt`,
`exampleClock`, `exampleStorage` and `exampleCause` certify the
concrete case. The executable computes the cyclic tag steps
independently and replays the raw Rule 30 rows, including both
site-85 interventions. Its finite checks supplement the Lean
proofs of the infinite-time claims.

```sh
python -m research forward_loom_recall
python -m unittest discover -s tests -p test_forward_loom_recall.py
```
