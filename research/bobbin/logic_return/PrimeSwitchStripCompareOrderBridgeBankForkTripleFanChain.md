# A computed command passes to the next register

One finite Rule 30 seed generates an increasing sequence of active
registers. The first three are at rays 29, 400 and 87867. A ray
number j refers to physical position j − t at tick t.

On **every adjacent pair** there is a common schedule with three
properties.

* The sender has just acquired an interaction among all its lower
  input bits. Its answer contributes to a write at the receiver.
* With all other phase bits held fixed in a suitable context,
  reversing the preceding command reverses this write. The old
  receiver and its nearby latch both start at zero. The new latch
  values are opposite.
* The new receiver bit stays recoverable up to lower-input
  corrections. The same register is the sender of the next link.

The schedule orders all links on every preparation. A sensitive
context exists separately for each link. The result does not
assert that one preparation makes every link sensitive.

## Inputs and operation

For a natural number w, advance the blank-exterior seed 0x2473
by 4w steps in the moving frame. The resulting initial patch
fits within sites 0 through 13 + 8w. From then on Rule 30 runs
without interventions. Different binary digits of w represent
independent choices of phase. Changing a digit can change many
cells of the patch.

At rank n write w in the form

```text
w = r + 2^n c + 2^(n+1) e + 2^(n+2) h
0 ≤ r < 2^n,   c,e ∈ {0,1},   h ≥ 0
```

The sender's output on the recent write is X. The actual receiver
update and following local action are

```text
pulse    = bias(r) XOR (selected(r) AND X)
command  = old receiver XOR pulse
latch'   = command AND NOT latch
```

The XOR of the selection table over all r is one. Thus its full
product term is present. The old receiver has even parity over
the choices of r and c for e = 0. The new command has odd parity.
The higher digits h do not affect this operation.

Choose r where selection is on. If the two old receivers for
c = 0 and c = 1 differ, translating time by the sender's half
period exchanges their values and complements one. The pulses
are exchanged without complement. The schedule uses this
alignment only when needed. One fixed e now makes both old
receivers zero. Consequently the following latch starts clear
on both runs, and the new command becomes its literal value.

For n > 0 the two choices of c also reverse the preceding command.
Every still earlier sampled command, old latch and new latch is
unchanged. The latest write at the sender precedes departure by
one through eight ticks. Its value reaches departure up to a
correction independent of c. The two physical paths have the
same XOR mask. For an odd site separation the path ends at the
adjacent equal copy of the pulse. Only the other copy directly
enters the update.

## Finite programming and the remaining limitation

Any prescribed finite list of clear or invert operations can be
compiled by appending one phase bit per command. This leaves the
earlier latch observations intact. The requested list is known
at preparation. All the patches are phases of one orbit, the
access times and destinations are fixed across inputs, and each
link uses a higher register. A reusable controller choosing its
own destinations and accessing arbitrary retained memory remains
open.

## Verification

* [Initial rows and first addresses](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChain.lean#L43)
* [Exchange and alignment](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainAligned.lean#L50)
* [Physical branch with a common prior zero](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainBranch.lean#L66)
* [Characteristic and shared mask](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainFlight.lean#L24)
* [Every adjacent link and the next handoff](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainProtocol.lean#L25)
* [Command compiler and patch bound](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainProgram.lean#L43)

The separate [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_chain.py)
checks eight inputs on the first two links. It first confirms
a periodic prefix through each latch, then replays each full
path at equivalent earlier dates. These are numerical examples.

| Rays | Fresh write | Departure | Receiver update | Words with prior zero and opposite results |
| --- | ---: | ---: | ---: | --- |
| 29 → 400 | 3215 | 3216 | 3400 | 0 and 1, 4 and 5 |
| 400 → 87867 | 1405904 | 1405905 | 1449637 | 1 and 3 |

Dates are ticks before each transition. The receiver command is
visible one tick after its update date. The new latch is visible
three ticks after that date.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_chain
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_chain
```
