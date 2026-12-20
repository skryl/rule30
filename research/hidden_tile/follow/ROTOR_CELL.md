# A live stored bit writes the returning A cell

This extends the [delayed rotor gate](ROTOR_GATE.md) with two equal-width
encodings of a data bit D. **Both values of D work on untouched runs.**
The two codes occupy the same 837 sites and supply exactly the same
western clock phase at every idle tick. F and G still use independent
masks east of this region. The data encoding never needs their contents.

Read site t + 472 at ticks 33 + 34·n and site t + 345 at ticks 6 + 34·n.
While the receiver waits, the former reads D and the latter reads 1.
This continues forever if the masks have no shared 1. The alarm station
also stays silent forever in that case.

When k is the first index with both input bits high, the following
events take place without edits or a timed reader.

| Event | Tick | Physical site | Raw bit |
|---|---:|---|---|
| Pulse reaches the receiver | 6058 + 3060·k | t + 837 | start of a high pulse |
| Data sampled | 6323 + 3060·k | t + 472 | D |
| A written | 6432 + 3060·k | t + 345 | ¬D |
| First 17-cell marker | 31172 + 11940·k | −1741 | D |

Both data and A contacts have the same phase as on every idle return.
A is a moving ray, so the read and write happen at different physical
sites. The stationary alarm watches two words beginning at −1741. Its
first bit reports the stored data.

## Two separate causal tests

At the actual sample, assign only the single live data cell the trial
value u. A then reads ¬u after 109 ticks, and the first marker reports u.
If A is also assigned a trial value a at the write, the marker reports
¬a regardless of the earlier data value or encoding. Neither intervention
changes the time of the first report.

| u | Generated A | A after second test | First marker bit |
|---|---|---|---|
| 0 | 1 | 0 | 1 |
| 0 | 1 | 1 | 0 |
| 1 | 0 | 0 | 1 |
| 1 | 0 | 1 | 0 |

This distinguishes the loaded **codeword** from the one **live cell**
that can override its result. No claim is made that the 837-site
initial encodings differ in only one bit. [CellSignal](../../../Rule30/HiddenFollowRotorCellSignal.lean)
shows the first marker is also a live storage contact. At each additional
1776 ticks, a cell another 612 sites west carries D. A one-site diagnostic
assignment at any such return controls every later contact. The triggering
event runs once after a delay with no fixed upper bound. Repeated data-dependent updates from
an unbounded computation remain open.

## Check the construction

[CellClock](../../../Rule30/HiddenFollowRotorCellClock.lean) establishes
the two idle codes and transfer from the same pulse generator.
[CellRead](../../../Rule30/HiddenFollowRotorCellRead.lean) proves the
unmodified computation and the diagnostic tests.
[CellFlow](../../../Rule30/HiddenFollowRotorCellFlow.lean) transports the
open-boundary [certificates](../../../Rule30/HiddenFollowRotorCellCheck.lean)
through the two raw sites.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_rotor_cell 101 011 1 --diagnostic
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_rotor*.py'
```

The AVX-512 replay for these operands finds D = 1 at tick 12443, then
A = 0 at tick 12552 and the first marker with leading 1 at tick 55052.
Changing only the data code to D = 0 reverses all three bits.
