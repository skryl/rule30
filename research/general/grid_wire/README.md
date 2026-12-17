# A fixed Rule 30 listener and a reusable moving tape

A single column of a periodic Rule 30 background reads `0101…`. Place a marker and three data bits anywhere along a specified arithmetic progression to the west. The first `11` in this column announces their arrival. Three ticks after the second high, three adjacent sites hold the output of a **Peres gate**. For input $(b,c,d)$ the output is

$$
P(b,c,d)=(b,\ b\oplus c,\ d\oplus(b\land c)).
$$

In particular, with a zero target $d$, the same column that announced the data now gives $b\land c$. With a high target it gives NAND. A second gate acts on the generated triple 47 ticks later. Both gates and the listener occupy the same ordinary Rule 30 evolution.

The computation continues on any literal tape behind the three bits. Each sample at the listener affects a later sample there within two ticks. A fresh tape digit also affects that later sample. At the same time, every finite prefix of the tape keeps returning unmodified on a frame moving one cell east per tick. [The data path](DATA.md) explains what is stored, how the generated values are used, and why the fixed listener sees a fresh digit at each tick.

## Build the initial row

Start with a one at every site divisible by seven and zeros elsewhere. Write a binary word $w$ by toggling site $-j$ exactly when $w_j=1$, starting at $j=0$. A finite word leaves the same period-seven background on both sides. No row other than the initial row is supplied.

Choose $m\geq0$ and set $k=112m+5$. Use $k$ zero digits followed by the marker `1`, then $b,c,d$ and any further tape digits. For example, $m=0$ and $(b,c,d)=(1,1,0)$ give the word `000001110`. Increasing $m$ changes the distance to the listener. Neither the listener nor the gate needs to know it.

## Read the fixed sites

Observe site 1 from the start. Let $k$ be the first tick of the first `11`. The proof shows this agrees with the index above.

| Tick | Site or sites | Observed bits |
| --- | --- | --- |
| $k,k+1$ | 1 | `11` |
| $k+2$ | 1 | $b$ |
| $k+3$ | 1 | $\neg(b\oplus c)$ |
| $k+4$ | 3, 2, 1 | $P(b,c,d)$ |
| $k+51$ | 50, 49, 48 | $P(P(b,c,d))=(b,c,d\oplus b)$ |

The first gate uses the generated XNOR at $k+3$. Replacing just that cell by $q$ in a separate diagnostic makes the next output $d\oplus(b\land q)$. Replacing only the generated three-cell register at $k+4$ by any triple $v$ makes the second register equal $P(v)$. The actual runs have no edits.

**Arming the listener matters.** On the input `000` at $m=0$ with a blank tail, the first pair is at 5 and 6 and the output at 9 is low. Another pair at 12 and 13 is followed by a high at 16. More generally, a finite tail can force any prescribed finite word arbitrarily late at this column while the original gate rejects. A listener that joins late and treats that word as sufficient evidence will make errors on some inputs.

## What this establishes

* An active oscillator can announce a deviation at unbounded distance. Even without remembering the first pair, two simultaneous positive tests detect whether an arbitrary tape ever differs from the background.
* The first pair lets a fixed listener identify a nonlinear gate output. Two more independent tape digits extend the gate. The [five-input calculation](DATA.md#two-further-tape-digits) includes an AND of three bits and an operation controlled by the generated XOR.
* The literal tape can be arbitrarily long. The gate register itself has fixed width. The tape prefix returns in the moving frame and the fixed listener sees the first gate only once under this protocol.
* The results give no universal instruction compiler or halting equivalence for an unbounded machine. The extra data after the marker can be arbitrary. That freedom is also the reason for the late-listener counterexample.

A [second installation](COUNTER.md) uses alternating spacers and the earlier five-cell clock. It gives a fixed single-bit OR detector, a moving three-bit down-counter, and exact transfer of packets of any finite width.

## Check the claims

From the repository root, the [replay](grid_wire.py) evolves complete finite light cones by Rule 30. The listener locates the first pair from the raw column. The distance supplies a simulation horizon for this finite check.

```sh
python -m research.general.grid_wire.grid_wire --distance 2 --data 11010 --tail 01101
python -m unittest discover -s tests/python/general -p test_grid_wire.py -v
lake build Rule30.GridWireLimits
```

The example gives a first pair at ticks 229 and 230. Sites 3, 2, 1 contain `101` at tick 233 and sites 50, 49, 48 contain `111` at 280. The [tests](../../../tests/python/general/test_grid_wire.py) include every three-bit and five-bit assignment, the causal edits, time intervals extending to tick 11,256, and the late false alarm.

| Lean result | Claim |
| --- | --- |
| [Beat.first_double](../../../Rule30/GridWireBeat.lean) and [Beat.positive](../../../Rule30/GridWirePositive.lean) | The oscillator and two fixed positive tests |
| [Peres.written](../../../Rule30/GridWireAlarm.lean) and [Peres.intervene](../../../Rule30/GridWirePort.lean) | The first-pair protocol and the conditional write |
| [Peres.coupled and Peres.selected](../../../Rule30/GridWireRelay.lean) | Two gates with a live intermediate register |
| [Five.combined](../../../Rule30/GridWireContinuation.lean) | New inputs acting on previously generated data |
| [Stream.step_link and Stream.every](../../../Rule30/GridWireStream.lean) | Arbitrarily many dependencies at one fixed site |
| [Store.reuse and Store.distinct](../../../Rule30/GridWireStore.lean) | Repeated use and survival of the moving tape |
| [Stream.late_false and Stream.unframed](../../../Rule30/GridWireLimits.lean) | Why the first pair cannot simply be dropped |

All declarations above are under `Rule30.Grid.Wire`. The last module imports the full chain.
