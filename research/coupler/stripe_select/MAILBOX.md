# A delayed record meets a computed gate

The [seven-cell gate](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogic.md)
keeps computing while it waits for a record. The first occupied
slot brings three new bits. One of them combines with the gate
answer. That new value reaches two further writes. The five inputs
are separate initial cells. Later slots can contain anything.

## The incoming record

Put `11010AB` at sites 0 to 6. The gate computes Q = (NOT A) AND B.
Number slots from zero. Slot k ends at j = −85 − 16k. Write its cells
in increasing site order.

| Slot | Initial cells |
| --- | --- |
| Empty | `0000000000000000` |
| Occupied | `0000000000001EDC` |

All other cells are blank. Any finite list gives a finite patch.
A passive reader can start at tick 41 and inspect four neighboring
cells at sites −6−t through −3−t every eight ticks. The first nonzero
reading occurs at tick 41 + 8k exactly when k is the first occupied
slot. On an empty tape the reader sees zeros forever. It only needs
a clock modulo eight and the four cells. This detects a record.
An exact halting test for arbitrary programs remains open.

## Three connected writes

After the signal, wait 16 ticks. Call this tick T. Follow the
east-moving cells with initial positions j−2 through j+2. At tick
u, position i means the physical cell i+u. Let W = C XOR Q and
V = E XOR (NOT (C OR D)). Here a dash means the cell is not needed.

| Tick | j−2 | j−1 | j | j+1 | j+2 |
| --- | --- | --- | --- | --- | --- |
| T−1 | — | — | NOT C | 0 | NOT Q |
| T | V | D | W | 1 | Q |
| T+1 | V XOR (D OR W) | NOT D | NOT W | 0 | — |
| T+2 | — | D XOR W | W | — | — |

The first row produces W in one Rule 30 update. At T the actual W
controls a write to V. One tick later its complement enters the
write to the middle cell. At T+2 both W and D XOR W are present
side by side. The first write can happen as late as desired without
changing the seven-cell gate. E, independently of C and D, chooses
either initial value of V once the other data bits are fixed.

For example, take A=0, B=1, C=0, D=0, E=1. Then Q=1 and W=1.
The third bit is V=0 at T and becomes 1. The middle cell goes
from 0 at T to 1 at T+2. Changing just A to 1 leaves both values
at zero at those respective outputs.

## Copy a result while updating it

The first record can arrive after any requested number of rounds
with any finite number of distant receivers. Choose the copying
schedule first. The moving boundary of the incoming record stays
below the control ray until T. Up to that tick all higher receivers
continue to see the [original computation](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogic.md).
Choosing the first slot sufficiently far away permits all the
requested rounds.

There is also an exact simultaneous readout. For k ≥ 416,
T = 3,385 + 8(k−416). At T the main cell on ray 29 holds W,
and these thirteen receivers hold Q.

```
93  105  130  134  150  162  177  188  226  294  303  335  370
```

Here ray r means physical site r−T. One tick earlier all thirteen
receivers were high. If C is high, the new value W is the opposite
of every copy. [Try the gate alone](https://rule30.computer/#proof?lab=fanout).

## Why it works at every distance

Before the scan the four incoming sites evolve with blanks on the
east side. Eight ticks restore them. The logic region separately
returns every eight ticks through its first 35 rays. The two parts
therefore give one of sixteen possible 41-cell windows, independent
of the number of empty slots. The update cones needed through T+2
fit inside this window.

In the east-moving frame each bit is XORed with the OR of the two
bits to its east. Restoring the eastern suffix after P ticks restores
the next bit in at most two such periods. Starting at the blank
suffix gives a common period of 2^(95+16k) for every cell from j−3
eastward. This is a sufficient bound. The entire local calculation
therefore repeats indefinitely on those moving rays, including
restoration of the original record and the gate. The same record
returns. Access to a new independent slot on the next visit remains
open.

## Verification

* [Input pins and finite support](../../../Rule30/CouplerStripeSelectMailboxTape.lean)
  and [exact first arrival](../../../Rule30/CouplerStripeSelectMailboxAlarm.lean)
* [Arrival window](../../../Rule30/CouplerStripeSelectMailboxMeet.lean)
  and [kernel-checked transition](../../../Rule30/CouplerStripeSelectMailboxTable.lean)
* [Whole suffix return](../../../Rule30/CouplerStripeSelectMailboxCycle.lean)
  and [writes on every return](../../../Rule30/CouplerStripeSelectMailboxResult.lean)
* [Simultaneous old and new answers](../../../Rule30/CouplerStripeSelectMailboxCopies.lean)
  and [arbitrary earlier copying rounds](../../../Rule30/CouplerStripeSelectMailboxSpread.lean)
* [Forward replay](coupler_stripe_select_mailbox.py)
  and [tests](../../../tests/python/coupler/test_coupler_stripe_select_mailbox.py)

The AVX-512 replay checked all 32 five-bit assignments with
0, 1, 2, 64, 416 and 8,192 leading empty slots, including a second
occupied slot. The last group produced W at tick 65,593.
These replays check the first transaction. The infinite return
and absence of a false alarm on an empty tape use Lean.

```sh
lake build Rule30.CouplerStripeSelectMailboxResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_mailbox
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_mailbox
```
