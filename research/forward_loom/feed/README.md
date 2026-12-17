# A generated Queue bit drives a moving register

The [Relay](../../compass_queue/flare_relay/README.md) and the three-state
[Switch](../switch/README.md) now form a causal chain. A single
initial row runs both. The register is launched by a physical packet
from Relay. The packet passes through an arbitrary finite list of
three-state transformations. The only detector checks **0011 at sites
−2 through 1** on every ordinary Rule 30 tick. There is no external
reader, feedback, in-run installation or deadline for rejection.

## What reaches the register

Use either Relay tape b01(101)ᵐ followed by the opposite of b.
The cyclic table is 1, 1, 01 with slot 1 marked. Both launchers make
m+1 prior pair writes. For b=1, after all original bits have been
consumed, a generated one is marked. For b=0 the tape cycles forever
without marking. The same 10 edge appears at the moving promotion tap
on **both** orbits. It cannot serve on its own as the indicator.

Let t=3(m+1) and d=189+209t. At time d the first two register
indicators give the exact Relay verdict (`Feed.firstState`). A
positive packet is state A and an undisturbed plate is state C. The
state at every raw operation boundary is given by `Feed.observe`.
Changing just the positive promotion site at tick t+12 in a separate
diagnostic makes those two sites match the ordinary negative branch
at **every** subsequent operation boundary, and makes the eventual
alarm equal to the negative branch's alarm. See `sameState` and
`diagnostic`. This can turn the final report either off or on.

For l raw operations let r be the ceiling of d/900 and n=206(l+11r).
Place the unchanged Relay patch 143(19l+206r) sites farther east. Its
clock and blank exterior are preserved. The lower controller is
prepared against the period-143 plate with d additional backward
ticks. `prelude` preserves all source cells at sites 8 and above
through tick d after the shift. `flow` and `meeting` prove that
the ordinary row supplies the register and its next controller at
that time. The extra distance protects the fixed detector. State A
after the last operation gives a first report at **d+78l+26n+16**.
Either other state excludes the report forever.

## A literal input supplied by Relay

For the [four-slot pair program](../pair/README.md) with appendants
00, 11, empty, empty, `Feed.Pair.exact` handles **every binary input**
and any auxiliary launcher depth m. The first bit b selects the Relay
tape. The remaining bits and length specify the controller. Changing
only the first bit leaves **every initial cell below the Relay patch
identical** (`separate`). The upper patch contains the ordinary
Relay endpoint encoding. For an empty pair-program input the launcher
uses b=0. Relay is an auxiliary computation supplying one input to
this second table. The two tables and their marked events are distinct.

For an input beginning with one, `Feed.Pair.redirect` proves that a
single promotion edit yields exactly the alarm decision for replacing
that first input by zero. `checkpoint` locates the updated register
after each nonempty first-scan prefix. On the parity family of b000
frames followed by 0100, `parity` proves reversal for **every**
continuation of an initial 1000 frame. The first literal can therefore
matter after arbitrarily many further state updates.

## Verification

Import `Rule30.ForwardLoomFeedTrial`. The independent replay checks the
common promotion edge, every register state and the fixed detector.
For m=0 the unedited 10000100 reaches 0011 at 385788. The edited orbit
and the ordinary 00000100 have the same register trace and no alarm
in the sampled cone. Lean proves their permanent silence.

```
python -m research forward_loom_feed 10000100 --register-only
python -m research forward_loom_feed 10000100
python -m research forward_loom_feed 10000100 --edit
```

The time d is fixed by the auxiliary launcher's length. The operation
list is prepared before launch. This result does not give an
arbitrary-time Queue receiver, an autonomous growing command tape
or a universal simulator.
