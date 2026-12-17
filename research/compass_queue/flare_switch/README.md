# A single Queue bit decides whether the alarm ever fires

The ordinary detector watches `0011` at sites −2 through 1 on every
Rule 30 tick. The same construction handles an empty tape, either
one-bit tape, and pairs with arbitrarily many earlier writes. A
separate diagnostic reverses the verdict by changing just one cell
at the generated head. Permanent silence in each case is a Lean
theorem.

The cyclic table has appendants `1`, empty, and `01`. Phase 1 on a
one is marked before execution. The longer inputs are the same as in
[Relay](../flare_relay/README.md). Write t = 3(m+1), with m ≥ 0.

| Tape | First mark step | Bit sampled at tick, site | First ordinary alarm | First alarm with one change |
| --- | --- | --- | --- | --- |
| Empty | Never | 98, 913 | Never | 1921 |
| `0` | Never | 98, 913 | Never | 1921 |
| `1` | 1 | 98, 913 | 1921 | Never |
| `101 (101)^m 0` | t+1 | t+6, 211+104t | 425+209t | Never |
| `001 (101)^m 1` | Never | t+6, 211+104t | Never | 425+209t |

The last column counts from the start of the original run. The
diagnostic changes a cell after sampling that tick. No ordinary
orbit or detector performs this change.

## Two keys for a free upper continuation

Let a = 12+13n. The periodic wall to the left of a has phase 37
at a. At sites a through a+16, pack the seventeen bits with the
lowest site first.

| Key | Reports on | Next socket |
| --- | --- | --- |
| `0x2d1` | Bit 0 at a+17 | Three ticks later, identical polarity |
| `0x26d1` | Bit 1 at a+17 | Three ticks later, inverted polarity |

Everything beyond the sampled bit is arbitrary. Three Rule 30
ticks produce the [Flare socket](../flare/README.md) with
gate at a+7. If its terminal is low, the first report occurs after
3+26(n+2) ticks from the key. Otherwise the detector stays silent
forever. These statements hold for either key anywhere on the
specified lattice.

Why does an earlier pulse never count? Assume the initial wall
extends at least through site 1. No key time or distance is needed.
At the first departure from the wall, there are only eleven possible
17-bit predecessor profiles for the two keys and all of their earlier
rows. Each step backward moves the departure strictly left. The
finite check covers 13 profiles and all four continuations needed
to reconstruct the next predecessor. Neither opening profile recurs
in this set. The initial wall therefore keeps every earlier departure
to the right of the detector. Its phase excludes `0011` throughout.

This argument covers every prior tick, including those before an
opening at an unspecified time. It also shows that **a key is
single-use**. The alarm does not search for keys or measure the wall.
The profiles are proof invariants.

## The geometric limit

The predecessor table supplies a signed correction c, between −11
and 21 inclusive, attached to each profile. If the opening at a
occurs after u ticks and the initial boundary was at l, then

```
3a = 3l + 26u − c
```

Consequently a key aimed at a moving ray i+u needs 23u+36 ≤ 3i.
If the initial patch is blank from r onwards, 23u+12 < 3r. With
a right period d starting at r, the more general bound is
23u < 3r+429d+15. These are uniform obstructions to using just
this pair of keys as an unbounded recurring guard.

## Installation and actual launches

The header 27 has period two. Its three inner cells store the
raw bits `101`, with fixed appendant lengths 1, 0, 2. The retained
upper ray starts at tap 4. Its low-site-first initial word is

```
walk(27 << 7, 2 * (launch(0, w) % 32) + 1)
```

For a short input, w is the input itself. For either long input,
copy the last, first and last bits. The first three symbols of the
source tape after t commands are exactly these bits. The modified
board keeps the whole retained ray on every tick. Every other tap
is available to the moving Queue reader.

The encoder sets a particular delay, independently of the input
values within each length. It uses n = 68 and 98 ticks on the
short inputs, and n = 14+8t and six ticks after the prepared
prefix on the longer ones. In each case, solve backward for the
lower patch with the first key and no supplied data bit. Each
inverse step needs the two upper boundary cells on a **strictly
earlier** tick. `Key.prepare` shows that the final continuation may
be replaced by zeros. The ordinary orbit itself supplies the bit
at the opening. The long case additionally uses t inverse ticks
with a blank right exterior, as in Relay.

On input `1`, the first command writes a one and waits 49 two-tick
strobes. The newly marked head changes the moving tap from one
to zero at tick 98. This command uses the actual Queue throughout.
On each long positive input, the last original zero takes three
two-tick strobes to expose the one appended by the first command.
Both branches have made m+1 writes of `01` by the end of their
prefix. In the negative case the nonempty source returns to its
state every three commands, with two appends per recurrence.
The moving Queue continues to execute those commands forever.

The prepared prefix is a separate part of the simulation. A passive
reader recovers its current source state from the two boundaries,
the profile, and sixteen upper cells. Its search can be unbounded.
The stationary alarm only examines four cells.

The source restriction matters. Outside the two families, `0101`
encodes to the same row as `0011`, despite reaching a mark on the
second command. The encoder cannot handle arbitrary tapes or the
unknown first marked command of a general cyclic computation.

## Checks

```sh
make orbit_fast
python3 -m research compass_queue_flare_switch --count 0 --diagnostic
python3 -m research compass_queue_flare_switch --count 32 --diagnostic
python3 -m unittest discover -s tests -p test_compass_queue_flare_switch.py
lake build Rule30.CompassQueueFlareSwitchResult
```

The [replay](compass_queue_flare_switch.py) checks finite cones.
For m = 32, the positive run first marks at source step 100,
opens at physical tick 105 and reports at tick 21,116. The live
negative run remains silent through the sampled cone. The two
one-cell changes reverse these observations. The permanent claims
are kernel proofs. The [tests](../../../tests/python/compass_queue/test_compass_queue_flare_switch.py)
also reproduce all 52 backward table cases and both polarities.

All theorem names below begin with
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare`.

| Lean modules | Results |
| --- | --- |
| [KeyTable](../../../Rule30/CompassQueueFlareKeyTable.lean), [Key](../../../Rule30/CompassQueueFlareKey.lean), [KeyGuard](../../../Rule30/CompassQueueFlareKeyGuard.lean) | `Key.previous`, `Key.clear`, `Key.unique` |
| [KeyOutput](../../../Rule30/CompassQueueFlareKeyOutput.lean), [KeyToggle](../../../Rule30/CompassQueueFlareKeyToggle.lean) | `Key.sent`, `Key.exact`, `Key.diagnostic` |
| [KeyBound](../../../Rule30/CompassQueueFlareKeyBound.lean), [KeyQueue](../../../Rule30/CompassQueueFlareKeyQueue.lean) | `Key.horizon`, `Key.blank`, `Key.qualified`, `Key.limit` |
| [KeyInstall](../../../Rule30/CompassQueueFlareKeyInstall.lean), [KeyPrepare](../../../Rule30/CompassQueueFlareKeyPrepare.lean) | `Key.saved`, `Key.opens`, `Key.prepare` |
| [Switch](../../../Rule30/CompassQueueFlareSwitch.lean), [SwitchSource](../../../Rule30/CompassQueueFlareSwitchSource.lean), [SwitchCode](../../../Rule30/CompassQueueFlareSwitchCode.lean) | Clock, source transfer and common encoding |
| [SwitchOutput](../../../Rule30/CompassQueueFlareSwitchOutput.lean), [SwitchMove](../../../Rule30/CompassQueueFlareSwitchMove.lean) | `Switch.physical`, `Switch.appended`, `Switch.promoted`, `Switch.changed` |
| [SwitchLive](../../../Rule30/CompassQueueFlareSwitchLive.lean), [SwitchRun](../../../Rule30/CompassQueueFlareSwitchRun.lean) | `Switch.recurringRead`, `Switch.simulation`, `Switch.localized`, `Switch.smallCase` |
| [SwitchRead](../../../Rule30/CompassQueueFlareSwitchRead.lean), [SwitchResult](../../../Rule30/CompassQueueFlareSwitchResult.lean) | `Switch.decoded`, `Switch.unbounded`, `Switch.smallMark`, `Switch.shortOff`, `Switch.alias` |
