# Repeated reads on a growing bank

At tick t, ray p means the actual Rule 30 site t+p. At selected ticks
the ray p=3 emits one bit after another, in the order of the original
records. After admission n it replays every record through n. A second
instruction set can emit results of gates computed from independent
literal operands. No operator intervenes in these runs.

The read dates are external. They grow very quickly. The general infinite
layout requires a sparse nonperiodic supply of future records. Every
finite prefix of the demonstration works with blank exteriors.

## Two choices of record format

The 42-cell [literal format](../../../Rule30/BobbinRelayBankFourBus.lean)
takes one bit b per record. Initialize the word 0x19a60300c0 with the
least significant bit at the port and set bit 27 to b. At its first
arrival the record broadcasts b. At every later arrival it passes the
newest broadcast unchanged and exposes b as a local operand.

The 43-cell [gate format](../../../Rule30/BobbinRelayBankFourWrite.lean)
mixes two instructions freely. Both take the same space and time.

| Instruction | Constant bits | Operand positions | Local operand x | Broadcast y |
| --- | --- | --- | --- | --- |
| Store c | 0x3476180600 | c at 23 | c | 1 |
| Request a,b | 0x334c048140 | a at 25, b at 19 | 1 | a OR b |

Each operand occupies one site in the initial row. Changing a or b has
no other effect on that row. The OR result comes from the evolution.
A store followed by a request lets the old register compare its c with
the OR of the two new bits. Each request reaches all previous stores.

[Response](../../../Rule30/BobbinRelayBankFourResponse.lean) proves the
following simultaneous raw bits for each port p after the first port.
Here x belongs to the older record and y to the newest one.

| Ray | At the read date |
| --- | --- |
| p | y |
| p − 1 | x AND NOT y |
| p − 2 | NOR(x,y) |
| p − 3 | x XOR y |
| p − 4 | x AND y |

Three ticks later ray p contains x. Any fixed choice of instruction
stream with default operands is a common background for inputs differing
in finitely many records. Only the literal sites in those records change.

## Replays

Let L₀ = 3, Dₙ = 2^(Lₙ+46) and Lₙ₊₁ = Lₙ+46+6Dₙ. The first port
is p₀ = 3. Distinct records have gaps of 6Dₙ zeros, so the next port
is pₙ plus the width of record n plus 6Dₙ. Both formats use the same
clock.

Record n arrives at tick Dₙ−4. Before the next arrival, at each tick
Dₙ+Dᵢ−4 for i = 0,…,n, ray 3 emits the broadcast from i again.
All its original local comparisons repeat too. For example, broadcasts
1,0,1 give the following subsequence of the trace at ray 3.

```
arrival   replay
   1      1
   0      1 0
   1      1 0 1
```

[Replay](../../../Rule30/BobbinRelayBankFourReplay.lean) proves this by
return of the entire active interval in the moving frame, protected by
a gap wide enough to exclude influence from future records throughout
the replay. All emitted values are raw cells. The proof makes no promise
about the intervening ticks.

[Rewrite](../../../Rule30/BobbinRelayBankFourRewrite.lean) gives a separate
diagnostic. Consider two literal tapes that agree above n. At tick Dₙ
the active records have returned. Change just the differing operand
sites at positions Dₙ+pᵢ+27 in a copy of the run. Every future reading
on every nonnegative ray then agrees with the second tape. This proves
precise sensitivity to a set of stored bits. It requires a physical edit
to perform that arbitrary replacement.

## Small direct replay

The [21-cell demonstration](../../../Rule30/BobbinRelayBankFourBusDemo.lean)
uses its own shorter layout and returns in 256 ticks. Start from 0xa600
with c at site 7, a at 20 and b at 17, on a blank background. Ray 4
shows c at tick 2 and NAND(a,b) at tick 252. Rays 0 through 4 at that
tick have the five gate outputs above for x = c and y = NAND(a,b).
In particular ray 3 gives c AND a AND b. Ray 4 carries c again at tick
255. Lean proves the behavior in every cycle for all eight choices.
The independent replay also compares against a copy with c changed at
tick 256.

```sh
lake build Rule30.BobbinRelayBankFourWrite Rule30.BobbinRelayBankFourRewrite Rule30.BobbinRelayBankFourBusDemo
python -m research.bobbin.relay.bobbin_relay_bus
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_bus.py
```

## Remaining gap

The growing layout supplies unbounded distinct stored bits and scheduled
replays. Each replay reconstructs the original operands. A computed
request still needs a way to change which instruction runs next, retain
a modified datum for subsequent execution and trigger a fixed local
alarm. These results alone do not simulate the five-rule FIFO.

The [constant-spacing relay](SHADOW.md) uses a live AND at site zero
and independently writable records with periodic stock.
