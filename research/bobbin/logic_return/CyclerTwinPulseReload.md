# The last count chooses the next count

The [delayed list](CyclerTwinPulseScan.md) enters a permanent hold
or growth mode at its first accepted nonzero residue. A different
representation lets the original five-appendant queue **make another
choice** after each such read. The controller always starts at zero.
Each instruction supplies two independent natural numbers, left and
right.

| Current count modulo five | Next action |
|---|---|
| 0 | Load the left count |
| 3 | Load the right count |

A load works for any size of the selected operand. To make another
choice, the newly selected count must again have residue 0 or 3.
There is no restriction on the unused operand. Five sweeps implement
each load. Five more sweeps select either of two arbitrary final
source states, including their write phases. Exhaustion then agrees
exactly with exhaustion of the selected state.

The next choice uses one bit of the loaded value. The unbounded
value is physically present as a run of highs, but the continuation
of this particular program depends only on its residue. Each
instruction consumes a supplied pair. The result concerns the
binary cyclic-tag source and leaves the autonomous Rule 30
interpreter open.

## How the control value returns

High labels are positions of ones modulo five. The frame for value
n consists of the pending labels followed by 4n copies of label 3.
Its rear write phase is 1+n modulo five. In the first sweep each 3
produces one low bit. Together they bring the rear phase to 1.
They have no high descendants.

The two possible histories at the start of a gate are thus
`11111` and `41111`. A fixed packet for each possible pending
label recovers that label under either history. The current pair
comes after this encoded continuation. Each operand occurs in two
packet runs, each with multiplicity equal to the operand. The
first two runs supply the new 3s. The last two runs set the rear
phase.

| Packet for one unit | On the selected side | On the other side |
|---|---|---|
| Ink | Emit `3333` | Emit nothing |
| Push | Advance the fifth phase by one | Keep every phase |

Both ink packets preserve all the entering phases. Each push has
no surviving descendants and works for every entering fifth phase.
Consequently the new count m leaves **exactly 4m threes** behind
the recovered continuation and rear phase 1+m. These are the two
pieces needed for the next gate, with no adjustment to the running
source.

[Reload.reload](../../../Rule30/BobbinLogicReturnCyclerTwinPulseReload.lean)
checks this transition. The finite packet checks use kernel
reduction. [Relay](../../../Rule30/BobbinLogicReturnCyclerTwinPulseRelay.lean)
proves `checkpoint` at any earlier gate boundary, `continues` for
the later execution, `raw` for the actual binary queue and `empties`
for eventual exhaustion.

## Limits of the installation

The pending word is encoded again at each earlier gate. Every
letter has an image of length at least 20. For r pairs and a
terminal release word with M labels, `cost` proves at least
20^r M labels in the initial program, before counting the
additional pair fields. Only the representation of the live
count is regenerated. A controller that replenishes instructions
or reads more than this two-way residue would need further work.

## Replay on individual commands

Choose the second pair (3, 0) and the first pair (5, 1) or
(8, 1). The terminal program on the left is empty. On the
right it keeps a single high at residue 2 forever at phase 1.
Both runs use the same second pair and terminal programs.

| First left count | Initial bits | Counts at sweeps 0, 5, 10 | Commands by sweep 15 | Remaining highs |
|---|---|---|---|---|
| 5 | 104,066 | 0, 5, 3 | 316,371 | 1 |
| 8 | 105,116 | 0, 8, 0 | 319,906 | 0 |

The [replay](bobbin_logic_return_cycler_twin_pulse_reload.py)
consumes each binary command in order and appends only the
corresponding source bits. Its expected frames are compared after
each group of sweeps. The tests include final programs at all five
rear phases.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinPulseRelay
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_reload 5 1 3 0
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_reload 8 1 3 0
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_pulse_reload
~~~
