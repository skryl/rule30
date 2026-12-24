# A single raw halt bit with external synchronization

A padded interpreter makes one physical cell, at site 12182 + t at
tick t, low exactly for a halting state **when sampled at genuine
[Escort](TWIN_GATED_BUNDLE_CHAIN_ESCORT.md) clock turns**. The
terminal test needs no data scan on the last visit. The ray is the
same on all inputs.

The qualification about turns is essential. Every input produces
exactly the same eight-bit periodic sequence on this ray, including
infinitely many lows. The information comes from the timings selected
by external probes. This gives a synchronized output and does not
provide an intrinsic halting pattern.

## Encoding the stop bit

Give each of the interpreter's 719 labels two slots. For label q
target slot 2 q if live and 2 q + 1 if stopped. Change both exits of
each conditional instruction this way. Execution commutes with the
change of labels. The residue encoding now adds a multiple of 1438 to
the slot number. A reachable argument is odd exactly at a stop,
and the entry argument is always even.

The new machine uses d = 8628, G = 4764312578. The first clock turn
on argument i has date 15 d i + 2 T i, a multiple of eight, where
T = 15 (8229 G − 1) d. Each further turn adds 3 T n ticks for the
incoming register n. Since 3 T is four modulo eight, every live turn
falls at phase zero. A terminal turn falls at phase four.

## Fixing the ray

Let W = 181116 G d. The loader now uses k = W i instead of the
shortest possible initial length parameter. Its time bias is
154 k + 634 − d i. Translate the patch 2932 k cells west, a multiple
of W. The western program keeps its absolute phase and the eastern
edge stays at site 12186. The start of the probe path shifts with
the patch. These costs are enormous but independent of the eventual
run time.

The first five eastern bits are in phase seven of the
[Dial](TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE_DIAL.md) clock. At the
site four places west of the advancing edge, the successive bits
are 10010110, repeated. Sampling at the two phases above gives one
on every live visit and zero at the terminal visit. The bit is far
from the moving probes. The test correlates the two regions at the
same instant.

## Verification

In `Escort.Wake.Dial.Signal`, `simulates` and `tagged` handle the
program transformation. `outsideFixed`, `current` and `correct` prove
the common exterior, synchronized bit and reduction for all encoded
two-counter instances. `periodicOnly` and `falsePositives` state
the limitation. The AVX-512 replay samples five eastern cells on a
small d = 4, G = 14 case with prescribed turn dates 0 and 20,736,900.
It finds a stray low already at tick four. It checks neither the
full probe paths nor the large fixed interpreter numerically.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalCorrect
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_dial_signal.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_dial_signal
```
