# A positive test that restores the Flare gate on a miss

Reed makes a [Penta Pulse](../../penta/tempo/README.md) head bit the first
decision at a receiver that remains live on a miss. Eight ticks
after the contact a physical [Wicket](../../coupler/wicket/README.md) holds the
complement of the head. A high head supplies the entire Wicket
release word. A low head restores the original four-cell receiver
after eleven ticks.

This solves the rearming problem of the [one-use Pin](../pin/README.md)
at the first appointment. It leaves **delivery and authentication
of later tests** open. A later unrelated word can set off the alarm.
Each Penta installation still requires a chosen visit.

## What the station does

Choose `b = 3 + 13n`. Strictly west of b, use the Flare background
with phase 119 at b. At b put `0001` in increasing site order.
At ticks `11j`, the four cells b+4 through b+7 are the inputs.

* A second `0001` triggers. In eight ticks the six cells at b become
  `011011`. The first spatial `0011` at sites −2 through 1 comes
  `16 + 26n` ticks after the triggering test.
* All fifteen other inputs restore the entire western half through
  b+3, including the same `0001`, eleven ticks later. The next input
  comes from ordinary Rule 30 evolution. No assumption about the
  rest of the eastern data is needed.

[Reed](../../../Rule30/CopperGuardReed.lean) checks every transition over
eight-site windows allowing both eastern continuations.
[Run](../../../Rule30/CopperGuardReedRun.lean) handles unbounded waiting and
[Wicket](../../../Rule30/CopperGuardReedWicket.lean) identifies the first
release exactly. The detector itself can use an ordinary site-2
heartbeat on the aligned installations below.

## Wiring an actual binary head

Prepare `0001000` just before the raw cell A at time T. With
`A = b + 7`, the last input cell is positive and literal. The
[diagnostic intervention](../../../Rule30/CopperGuardReedHead.lean) that
changes only A reverses the current test. The [western preparation](../../../Rule30/CopperGuardReedDock.lean)
uses just two raw histories strictly before T. All rays at and above
the selected one retain the original source execution forever.

[Signal](../../../Rule30/CopperGuardReedSignal.lean) covers the initialization,
all ordinary ticks and the fixed detector. For a [Chorus slot](../../../Rule30/CopperGuardReedSlot.lean)
with `T ≡ 1 mod 26` and `H ≥ T`, use

```
A = 49 + 143 (H + 1) − floor(T/2)
D = 94 + 286 (H + 1).
```

The first missing high at site 2 occurs at D exactly when the
chosen head is high. A miss allows a later report at D + 11k.
[Pulse](../../../Rule30/CopperGuardReedPulse.lean) and
[PulseWicket](../../../Rule30/CopperGuardReedPulseWicket.lean) prove this for
the fixed five-appendant source. The theorem relating these first
tests to two-counter halting quantifies over **separate rows**.
The all-time theorem on one row detects the first actual `0001`
input at the gate.

## Three successive physical deliveries

[Three](../../../Rule30/CopperGuardReedThree.lean) proves a short independent
test of delivery. Place the following 30-bit word at b, low site first,
with an arbitrary eastern continuation.

```
0x108 + 2^7 a + 2^12 c + 2^20 d
```

The three independent bits reach b+7 in order at 0, 11 and 22,
through the first high. Before that high, the other three inputs
are always zero. The following [replay](copper_guard_reed.py) uses
b = 81 and a blank east. The last row exposes a false positive if
later inputs are left unqualified.

| Bits | First trigger | First site-2 double zero ends |
| --- | ---: | ---: |
| 1xx | 0 | 171 |
| 01x | 11 | 182 |
| 001 | 22 | 193 |
| 000 | 286 | 457 |

The first three rows have the three-bit source interpretation.
The late trigger on 000 is a finite replay of the subsequent
uncontrolled input. The [tests](../../../tests/python/copper_guard/test_copper_guard_reed.py)
also compare projected masks, native and scalar trajectories,
different eastern periods and single-cell interventions.

```sh
make orbit_fast
python3 -m research copper_guard_reed
python3 -m unittest discover -s tests -p test_copper_guard_reed.py
lake build Rule30.CopperGuardReedThree Rule30.CopperGuardReedPulseWicket
```
