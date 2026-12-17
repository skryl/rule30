# A finite-state cellular observer for Rule 30

One fixed nearest-neighbor cellular automaton now implements the
[divider network](../divider/README.md). It starts with finite
data between fixed periodic backgrounds. It reads the actual Rule 30
orbit and announces halting at **site zero of its auxiliary layer**.
The construction has no external appointments or instructions
after initialization.

**This proves a statement about a larger cellular automaton.**
Its cells contain memory and communication channels in addition
to the binary Rule 30 state. The alarm is in one of those channels.
It remains open whether Rule 30 alone is universal.

## The exact theorem

For every finite two-counter program and starting configuration,
use the [fixed five-appendant interpreter](../../penta/overview/README.md) to obtain the
input. [Product](../../../Rule30/TrackChimeFabricProduct.lean) proves

```lean
(∃t, (field Penta.Fixed.source (Penta.Fixed.input q s) t 0).back = true) ↔
  Halts (Two.step q) (Two.stopped q) s
```

The bit is high again after any finite cutoff on halting inputs.
Otherwise it stays low forever. The initial return lane is clear
at every site. The `raw` projection agrees with ordinary Rule 30
on every orbit, including product inputs outside this encoding.

## What a cell stores

| Field | Work performed each tick |
| --- | --- |
| Binary cell | Apply Rule 30 to the three binary neighbors |
| Comparison flag | Compare the new bit to a moving reference and update the pulse label |
| Processor | Run a pair of startup stages or the latched writer and its fixed-size registers |
| Message | Supply the pulse and cyclic table phase to the next ray |
| Return bit | Send any alarm one cell west |

There is one local rule for all sites and all ticks. A reference
column stands still. Processor memory moves one cell east per tick.
A message going to the next processor stays at the same physical
site for one tick. Each sender and receiver therefore uses only
its immediate neighbors. The auxiliary state space is finite for
the fixed interpreter, although its size is far beyond what a
literal transition table could practically store.

The binary lane never reads the other fields. As a diagnostic,
keep every initial auxiliary field unchanged and replace the binary
row with zero everywhere. [Quiet](../../../Rule30/TrackChimeFabricQuiet.lean)
proves that this silences the alarm forever, even on halting inputs.
This checks dependence on binary activity. It does not show that
the raw cells alone implement the auxiliary logic.

## Fixed backgrounds

Write D for the first blank after the header. The finite data word
covers sites −6 through D. Its length increases by one per input bit.
To the west the binary cell follows the period-143 Flare pattern and
the auxiliary processor is fresh. To the east every cell has zero
binary value and an idle auxiliary state. These backgrounds and the
cell rule are the same for every encoded program.

## Lean proof map

* [Small](../../../Rule30/TrackChimeFabricSmall.lean),
  [Digits](../../../Rule30/TrackChimeFabricDigits.lean) and
  [Register](../../../Rule30/TrackChimeFabricRegister.lean) give finite covers,
  filter states and exact bounded shift registers.
* [Loader](../../../Rule30/TrackChimeFabricLoader.lean) and
  [Processor](../../../Rule30/TrackChimeFabricProcessor.lean) compile the
  input prefix and writer into one finite processor type.
* [Node](../../../Rule30/TrackChimeFabricNode.lean) and
  [Plane](../../../Rule30/TrackChimeFabricPlane.lean) implement local
  communication in ordinary Rule 30 space and time.
* [Product](../../../Rule30/TrackChimeFabricProduct.lean) proves
  `Fabric.finite`, `Fabric.binary`, `Fabric.observed`,
  `Fabric.universal` and `Fabric.skipped`.
* [Tails](../../../Rule30/TrackChimeFabricTails.lean) proves the finite
  data layout, fixed backgrounds and initially clear alarm.

The [native replay](../divider/README.md#native-replay) runs
small instances of the equivalent signal network. The product
proof covers arbitrary durations and the fixed universal source.
