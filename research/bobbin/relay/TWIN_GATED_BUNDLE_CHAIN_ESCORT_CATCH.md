# A raw stop bit at the meeting itself

Launch both [Escort](TWIN_GATED_BUNDLE_CHAIN_ESCORT.md) probes at
site 408. A low starts an instruction. When both return to the same
cell on the same tick, read that cell. A high ends the computation.
A low launches the next instruction from that exact cell.

**No separate halt scan is needed, even on the last step.** Both
return paths now land on an actual bit of western stock. A live
result restores the complete row invariant with the new argument.
The stop bit is visible immediately at that contact. The construction
works without a time limit for the
[padded interpreter](TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE_DIAL_SIGNAL.md)
on a fixed periodic background.

The probes remain external. Their individual motions are causal and
their only joint test is local co-location in return mode. Rule 30
itself has no demonstrated marker identifying that meeting. Every odd
candidate along the clock path also gives a high, including false
alarms if the data probe is ignored. This is a result about a
two-probe observer and leaves intrinsic universality open.

## What changed

The initial register i is positive and even. The live invariant
provides an active front of size d i and a periodic bank of d frames.
In the original coordinates the front reference is 408. The new
meeting site is s = 45279 G + 10389 places west of that reference.
Translate the initial input east by s so the new launch site is 408.
All inputs have the same exterior phases.

1. From a low, the probes take separate fixed strides, skipping the
   known initial high at the old reference. Each turns on its own
   first low. Only the data probe reads the multiplier, adjustment
   and payment fields, in sequence. The old stop wire is omitted.
2. For the padded interpreter the new value n obeys d n = a i + c.
   Both a and c are positive and even. On return the clock spends
   two front units per frame. The data probe uses half the old jump
   and half the old multiplier in its frame stride, spending two
   units for each corresponding return frame.
3. The two returns coincide exactly at data stride i and clock
   stride m = (d / 2) n. The front now holds d n. The complete frame
   count is r = 2 d i + m. For even n the program is back at phase
   zero. For odd n the bank has shifted by half a period.
4. The return paths include a correction of s cells on their first
   strides so the landing cell itself is the output. Both this
   correction and the initial shift are within the light cone.

## Why that cell works

At a frame boundary, the first adjustment record starts 45279 G
places into the western bank. Its weight is one plus the product of
the current frame multiplier and r modulo d. Every multiplier is
positive, so weight one identifies phase zero exactly.

After the first 1950 cells of that record, weight one gives five
copies of a 1687-cell selector, then a bridge. A larger weight gives
at least six copies. Bit three of the bridge is zero. Bit three of
the selector is one. This literal difference is at offset
1950 + 5 × 1687 + 3 = 10388 into the record, indexed from zero.
The western bank starts one cell west of the reference. This gives s.

The stop does not require applying any decoding to the raw bit. Its
meaning depends on the meeting. The same stock cells also occur in
the background without any computation.

## Verification

The namespace `Escort.Catch` includes `lamp`, `atFrame`, `contact`,
`reports`, `outbound`, `returning`, `serial`, `meeting`, `resumed`,
`outside`, `current`, `again`, `detector` and `alternative`. The
last theorem gives all rival clock highs and the exact condition for
the data probe to be present. The interpreter uses d = 8628 and
G = 4764312578. Its period is 7445042847775170144 cells.

The smaller native replay checks d = 2, G = 6, starting at 2 with
the even rule n = 4 floor(i / 2) + 1 and an odd stop. A direct light
cone samples the initial low, ten outgoing and field samples, and
the high on arrival at 5 at tick 9,627,645 and site −4,498,995.
The two path generators receive only the samples, independently of
the source-based validation plan. Tests of longer paths use expected
samples and are separate from this finite native replay.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchFinish
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_catch.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_catch
```
