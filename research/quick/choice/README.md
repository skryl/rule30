# A gate chooses where a recurring register runs

Choose any two-input Boolean function. Load the two data bits at
physical sites 15 and 16, the same sites for every function. The answer
selects one of two stations in the ordinary Rule 30 row.

| Answer | Clock origin | Beacon in increasing site order |
| --- | ---: | --- |
| 1, west | 8 | 00111 at sites 5 through 9 |
| 0, east | 15 | 0011011000111 at sites 4 through 16 |

The chosen beacon reports infinitely often. The other beacon stays
silent at **every** tick, including startup. These claims hold for every
finite data suffix appended to the layout.

## Replay

    python3 -m research quick_choice --gate 6 1 0
    python3 -m research quick_choice --gate 6 1 1
    python3 -m research quick_choice --route 1 1 1
    python3 -m research quick_choice --check --suffix 0x8fe11c019d --rounds 300

The first two runs select XOR. Changing just site 16 switches which
beacon will report forever. With zero suffix, the first west reports
in the first run are at ticks 31, 47, 63 and 79. The first east reports
in the second run are at ticks 55, 71, 87 and 95.

The replay computes the physical detector cone on each tick. After
the controller starts, it checks the whole remaining right word against
the independent integer evolution and verifies the copied bits.

## The ongoing operation

The initial left side is the same [period-seven background](../../general/watched/README.md)
in every case. From site zero to the left, read 0110010 repeatedly.
At sites 1 through 77 use twice the entry of `Decision.base`, lowest bit
first. Replace sites 15 and 16 by inputs a and b. The entry number g
specifies bit a+2b of g as the desired answer. Sites from 78 onward
can hold any finite word followed by zeros.

At tick 57 the entire physical row is in the [eight-tick
controller](../clock/README.md) frame at the selected site j. The remaining
word is whatever the startup computation has produced. Each round
updates both register cells at j+1 and j+2 by NAND of the current
register with an operand from j+3 through j+5. The longer beacon
patterns include clock bits that distinguish the positions.

In every span of 17 rounds there is a transfer. Write t = 57+8i for
the start of such a round and let d be the physical bit at j+4 then.

| Tick | Event |
| --- | --- |
| t+4 | Site j+2 holds d |
| t+6 | The selected beacon reports |
| t+8 | Both register sites j+1 and j+2 hold d |
| t+16 | Site j+1 holds NAND of d and the operand read at t+8 |

The operand is one exactly when sites j+3 through j+5 read 001.
At least one phase-six sample in every nine rounds does not report.
The selected channel therefore continues to change. Transfers use
evolving data, with no edits after initialization.

## A switchable half adder

A second layout has one selector and two operands. Load 0x920f632
at sites 1 through 57, lowest bit first, and set sites 9, 24 and 26
to the west selector, a and b. A finite suffix may begin at 58.

| Selector | Origin | Operation | Port pattern |
| --- | ---: | --- | --- |
| 1 | 8 | Carry, a AND b | 11000 at sites 6 through 10 |
| 0 | 15 | Sum, a XOR b | 00101011000 at sites 7 through 17 |

At tick 37 the register holds one and its operand is the selected
operation. Both ports are silent before tick 44. At tick 44 the chosen
port reports exactly when the selected operation is true. At tick 45
both register cells hold its complement. Further rounds continue to
compute. The other port never reports.

The beacons are separate from these two ports. They give the same
permanent distinction between the chosen and unchosen positions in
this second layout. Here the recurring transfers start from round
boundaries 37+8i. The chosen beacon may report during startup.

## Verification and scope

Import [QuickChoice](../../../Rule30/QuickChoice.lean). In namespace
`Rule30.Quick.Route.Decision`, `apart` identifies the two data sites,
`encoded` gives the fixed-tail input, `mounted` identifies the whole
shifted controller, `recurring` proves the perpetual output criterion,
and `separates` and `reuse` prove the transfer and subsequent use.
[QuickDecision](../../../Rule30/QuickDecision.lean) contains the 16 layouts.
[QuickBeacons](../../../Rule30/QuickBeacons.lean) and
[QuickLive](../../../Rule30/QuickLive.lean) use
[QuickActivity](../../../Rule30/QuickActivity.lean) and
[QuickChoice](../../../Rule30/QuickChoice.lean) uses
[QuickTransfer](../../../Rule30/QuickTransfer.lean).

For the selector layout, the corresponding theorems are `Route.apart`,
`encoded`, `first`, `operated`, `inactive`, `reports`, `feedback` and
`copies` in [QuickPorts](../../../Rule30/QuickPorts.lean),
[QuickStart](../../../Rule30/QuickStart.lean),
[QuickSelect](../../../Rule30/QuickSelect.lean),
[QuickRoute](../../../Rule30/QuickRoute.lean) and
[QuickChoice](../../../Rule30/QuickChoice.lean).

These layouts make one permanent choice and keep processing the
right-hand word. They do not yet implement an unbounded sequence of
programmable changes of controller or a universal machine.
