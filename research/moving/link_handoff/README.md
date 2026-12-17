# A fresh Canal link in 53 ticks

A 31-cell marker moves one station east. The old marker leaves a
phase-correct [Canal link](../../watch_head_canal/overview/README.md) behind it. Changing
one initial bit selects a westbound packet instead.

## Installation

Put the ordinary medium at phase 3 through site `d`. Load the
following integer from `d+1` eastwards, low bit first, with zeros
through `d+239`. The rest of the row is unrestricted.

```text
0x6db004057e3f1f3a80b253d17ce74a
```

* **Cell d+28 low** as written. The first 31 sites contain
  `0x517ce74a`. The last marker bit disagrees with the medium.
  On tick 53 the entire medium extends through `d+41` at phase 3,
  and sites `d+42` through `d+72` contain the same marker.
  The old station has stayed quiet throughout. The first 125
  installed sites suffice to guarantee this repair.
* **Cell d+28 high** with everything else unchanged. The old
  station first reads 01 on tick 112 with the packet `0xadb`.
  Every station `d−41n` has its first hit and the same packet on
  tick `112+129n`. The first 128 sites suffice for this branch.

The offset 41 in 53 ticks leaves one extra tick modulo 13.
That cancels the phase shift to the next station. The calculation
uses ordinary updates throughout. No bits change by intervention.

## What composes

[MovingLinkHandoff](../../../Rule30/MovingLinkHandoff.lean) proves the
intact lower half-line and marker transfer. If a later signal
forms at the new station with all preceding ticks quiet there,
[through](../../../Rule30/MovingLinkTerminal.lean) proves first arrival
at every old receiver. This transfers the timing guarantee over
the new link without restarting the detector.

The full 125-cell preparation is a hypothesis of the
repair theorem. With the specified zero padding, the new
station enters a [permanent lock](../link/README.md) at tick 187.
The old receiver stays silent forever. A repeatable supply of the
eastern preparation and a genuine queue-controlled switch remain open.

## Checks

```sh
lake build Rule30.MovingLinkTerminal
make orbit_fast
python3 -m research moving_link_handoff
python3 -m unittest discover -s tests -p test_moving_link_handoff.py
```

The native replay samples both branches at distances 0, 1, 5 and
13. The Lean proof handles every distance and the infinite quiet case.
