# Forge Drive passes a generated pair to another writer

[Watch 01 return](https://rule30.computer/#circuits?demo=growth&mode=forge&word=010100&t=1971) ·
[Watch 11 appear](https://rule30.computer/#circuits?demo=growth&mode=forge&t=1699)

Use the [Forge encoder](../forge/README.md) with cyclic tag rules
**(11, 01)** and any finite input whose ones occur only at odd
zero-based indices. The first sweep can write 01 or leave a slot
vacant. It cannot write 11. The receiver at site 0 acts on the first
generated train.

* On odd-length input each occupied pair issues 11 from its second
  digit. The fixed alarm recognizes these marked commands exactly.
* On even-length input every occupied pair issues 01. A further
  station receives this output, and the process repeats indefinitely.
  A tape with a one never exhausts. The alarm remains silent forever.
* With no ones, every slot stays vacant and the source tape exhausts.

Every run uses the same Rule 30 update throughout. The sensors for the
two writes are fixed spatial words, tested on every ordinary tick.
The target remains **issuing 11**, distinct from tape exhaustion.

## The two words

Positions below are relative to a station centered at c. The first
station uses c = 0 for every input. The digits in a word run from the
lowest to the highest site.

| Word | Sites | Incoming pair at the inlet | Output pair at the outlet |
|---|---|---|---|
| 111010101 | +64 through +72 | 01 at +11, +13 | 01 at +62, +64 |
| 11011110011 | −10 through 0 | 01 at −53, −51 | 11 at −1, 0 |

At the outlet these are the ordinary validity word and the Forge
alarm respectively. To identify the incoming pair, test the same
words **51 cells west**. The inlet leads the outlet by 51 ticks.
Neither test needs the input length, a slot count or an external
clock. There is no independent alarm at the inlet.

For a station at c = 272p with p a nonnegative integer, an input of
length n, and initial position i, put T = 272(n+p+i). The corresponding
inlet can be occupied only at T+16 and the outlet only at T+67. Both
are occupied exactly for a one at i. No other time gives a match.

At T+9 the pair written by the first sweep is visible at positions 0
and +6 on the ordinary route, or −64 and −58 on the marked route,
relative to c. Its second bit reaches the inlet seven ticks later.
Let r be +64 for the ordinary route or 0 for the marked route. At
T+66 the three neighbors at r−1, r, r+1 are 100. One ordinary update
writes the high bit at r. The companion digit is low at r−2 on the
ordinary route and high at r−1 on the marked route.

A diagnostic can turn off the high bit at the inlet, the outlet,
or the two intervening 17-tick returns. At each of those four times
the active bit is the **only** differing site between the whole row
and the ordinary evolution of the revised input with bit i cleared.
After this edit every later inlet and outlet loses exactly the selected
record. All other records keep their original dates. No edits are
used in the actual execution.

## What the queue theorem checks

Every occupied slot contributes two real commands. The first digit
is zero, so its append is empty. The second digit is one, so it
appends the pair from the current rule. Each vacant slot contributes
zero commands, including when there are unread items to its east or
west. At every outlet date the same row encodes the source queue
both immediately before and immediately after the slot. The readout
places all unread old entries before all newly issued entries. Moving
the dividing position through a vacancy changes neither the command
number nor the decoded queue.

For example, **01010** reaches the receiving head with queue 0101.
The first occupied slot issues 11 at source command 6 and tick 1699.
The old 01 is still waiting, so the queue is now 0111. The next
occupied slot issues 11 at command 8 and tick 2243, giving queue 1111.

For **010100**, the first three generated sweeps are as follows.

| Center | Occupied outlet ticks | Issuing commands | Writes |
|---|---|---|---|
| 0 | 1971, 2515 | 7, 9 | 01, 01 |
| 1632 | 3603, 4147 | 11, 13 | 01, 01 |
| 3264 | 5235, 5779 | 15, 17 | 01, 01 |

In general every outlet of an even-length input feeds the inlet
272n cells east after 272n−51 ticks. This identity holds on all ticks,
including vacancies. At every such station the next output comes
51 ticks later. The proof covers every source command on live
ordinary runs, for arbitrarily many sweeps.

## Scope

The alarm is fixed at 0 and the first generated sweep has a fixed
head. The continuing sweeps use **different stationary sites**. They
are local readouts on the same traveling clock strips. No independent
devices are installed there. After 17 ticks the entire physical row
has shifted 17 cells east. Thus the all-time transfer equations use
recurring phases of the same carrier. A later 01 is a recurrence of
that record. There is no bounce back to the same physical head, no
data growth in this loop and no general cyclic tag simulation.

The partition into sweeps, the slot order and the division between
older and newer records are part of the proof readout. The detector
uses none of them. Inputs with a first-sweep 11 still have the
original Forge alarm theorem. They are outside this continuation
theorem.

Import `Rule30.ForwardLoomForgeDriveResult` and open
`Rule30.ForwardLoom.Forge.Drive`. See `execution`, `detector`,
`transfer`, `handoff`, `queueAt`, `active_command`, `bypass`,
`live_coverage` and `veto`. The raw replay follows the full finite
dependence cone and checks both sensors at every selected station.

```sh
python -m research forward_loom_forge_drive 01010
python -m research forward_loom_forge_drive 010100 --sweeps 3
```
