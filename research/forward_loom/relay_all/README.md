# The Relay table on every finite binary tape

`ForwardLoom.RelayAll.exact` proves that **0011 at sites −2 through 1**
on some ordinary Rule 30 tick is equivalent to eventually reading a
one at slot 1 of the program **1, 1, 01**. It uses a single effective
encoding on all binary words. The empty tape is silent. Unlike the
original [Relay](../../compass_queue/flare_relay/README.md) endpoint encoding,
this one distinguishes 0101 from 0011, as proved in `aliasResolved`.

The new construction uses the [generated-bit handoff](../feed/README.md).
For the two original families the auxiliary Relay tape is the
**actual input**. Everywhere else the upper launcher is an auxiliary
computation. The remainder of the answer is obtained with a
three-state physical register. This table has a regular marked
language. No claim of a general cyclic tag simulation follows.

## Exact source test

Treat 1 as a token T and 01 as a token U. An input pass with no
mark writes T at each slot-0 one and U at each slot-2 one. The next
pass starts in slot q equal to the input length modulo three.

* At slot 0 only T is safe. At slot 1 only U is safe. Each safe
  token writes itself and switches slots. Surviving indefinitely
  requires an alternating list beginning in the right slot and
  ending with the original slot restored. If the final slot is
  wrong, the next pass starts with the wrong token. If it is right,
  a nonempty tape rotates through copies of 101.
* At slot 2 the first token is safe but writes the opposite token.
  T takes the source to slot 0 and U to slot 1. To keep the
  **newly written opposite token** safe, the remaining tokens must
  alternate from this slot and finish at its opposite.

`criterion` and `startTwo` prove these cases with the literal binary
tag steps, including the empty and recurring cases.

## Controller and launcher

Let n be the input length. The launcher level m is
max(0, floor((n−1)/3)−1). Its tape is b01(101)ᵐ followed by the
opposite of b, with b the first input bit or zero on an empty input.
The controller has n+1 transformations, each four raw operations.
A register error state is absorbing until the final test. The other
two states are the expected tokens.

* For q=0 the launch bit determines whether a T was already emitted.
  Each later literal is tested at its actual input slot.
* For q=1 an initial one forces a mark because its initial T is
  unsafe. In this case the controller complements the last bit
  of a nonempty suffix. The already reporting state is preserved.
  Thus the stored last bit is the XOR of the two endpoints,
  and the original two Relay families have identical controls.
* For q=2 the installer distinguishes the first one in the suffix.
  Earlier zeros receive neutral commands. That one and the launch
  state determine the new expected slot and the test of the final
  slot. All following literals use the same ordinary scan.

For d=189+627(m+1) the exact first report tick on a positive input is

```
d + 21736(n+1) + 58916 ceil(d/900) + 16.
```

`report` excludes all earlier ticks and proves permanent silence on
negatives. `band` gives the exact linear finite-patch length. The left
tail has period 143 and the right tail is blank.

## Causal checks and the passive reader

For any initial one, change just the promotion site in a separate
diagnostic orbit. `diagnostic` proves the eventual answer is that
of the same-control mate. The mate replaces the first one by zero
and, only for q=1 with a nonempty suffix, complements the last bit.

On the original pair of tapes 101(101)ᵐ0 and 001(101)ᵐ1:

* `original` proves equality of launcher and actual tape. `lower`
  proves that every initial site below the launch patch agrees.
* `prefixRead` recovers each intermediate source configuration
  on the prepared prefix by a passive projection of the upper
  region. The projection needs the region location and has no tick
  argument. `moving` preserves the subsequent upper moving rays
  for all time.
* The positive launcher reaches its first marked command after all
  initial bits are consumed. Each branch has already made m+1 pair
  writes. `changed` proves that flipping the promoted bit suppresses
  every subsequent report. The unedited orbit requires no intervention
  or passive reader. The negative source keeps writing forever.

These physical source statements apply on the two displayed
families. Other inputs use the same all-tape alarm theorem and
the auxiliary launcher described above. A controller that responds
to every future genuine marked head of an arbitrary Queue is open.

## Checks

Import `Rule30.ForwardLoomRelayAllRead`. The Python tests cover every
tape through length ten, the passive projection and selected register
trajectories. For full finite light-cone replays try

```
python -m research forward_loom_relay_all 1010
python -m research forward_loom_relay_all 1010 --edit
python -m research forward_loom_relay_all 0011
```

The first run reports at 168428. The latter two give identical
register traces and no report through the replay horizon. Infinite
silence is a Lean result.
