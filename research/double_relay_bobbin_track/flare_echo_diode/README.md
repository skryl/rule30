# Repeated Flare reports from a one-bit stream

At each ordinary tick read the OR of **sites −6 and −5**. Starting at
tick 5, report if the last six readings, oldest first, do not occur in
the infinite repetition of `10110010011`. These are all the quiet windows.

```text
001001 001110 010011 011001 011101 100100
100111 101100 110010 110110 111011
```

The input to this monitor is one Boolean per tick from two adjacent
physical sites. The monitor needs no launch date, command index or
initial phase. The OR and the six-reading check are external observations.

For any [armed Flare receiver](../../compass_queue/flare/README.md), let F be the
first tick with `0011` at sites −2 through 1.

* If F does not exist, no window ever reports.
* The first report is **exactly F + 12**.
* For every natural number k, at least one report falls in
  **[F + 26k + 14, F + 39k + 42]**. In particular an observer starting
  s ticks after F waits at most ⌊s/2⌋ + 59 additional ticks when the
  running six-reading history is available.

This strengthens the [seven-site observation](../flare_echo/README.md)
with a smaller spatial aperture. It trades five past bits and twelve
ticks of extra latency for the reduced aperture. Arbitrarily many earlier
missed reports leave later opportunities. The bound permits growing gaps.

## How the lost pair is recovered

The eleven cyclic factors of length five are distinct. Consecutive
quiet windows must therefore follow the same rotation of the clock.

Here is a local fact about **every** Rule 30 spacetime. In 25 consecutive
readings of that clock, the actual pair at offset 17 is forced. For
phases 0 through 10 at that offset, its possible values are

```text
11 00 10 11 00 00 11 00 00 11 10
```

To prove this, retain eleven neighboring bits from −6 through 4, allowing
both exterior bits to vary freely every tick. A 2048-bit membership table
at each step certifies that the reading disagrees with the prescribed
clock, the pair is already correct at offset 17, or every successor
satisfies the next table. All states pass at the start for all eleven
rotations. [Diode.recover](../../../Rule30/DoubleRelayBobbinTrackFlareEchoDiode.lean)
checks these implications with the kernel using the bit-parallel
[Center preimages](../../../Rule30/CenterMasks.lean). The Python test independently
intersects forward and backward reachable sets.

Every additional quiet reading forces another consecutive pair. Left
permutivity recovers one additional western bit of the row at offset 17
from each new pair. At F + 26(k+1) the original wave crosses a copy of
the station 13(k+1) sites farther west. Its `0011` is inconsistent with
the recovered clock. The interval above includes exactly the extra
readings needed to force that contradiction if no report occurs.
[Diode.extend, echo and gap](../../../Rule30/DoubleRelayBobbinTrackFlareEchoDiodeWave.lean)
make this quantitative.

For the first date, the last five flight steps are important. The wave
normally carries a wide set of possible words at its phase-zero seam.
Keeping just the actual descendants of phase 25 leaves only 6, 14, 22
and 30 as five-bit prefixes at F + 12. All four read high on the OR,
where the expected clock is low. All earlier readings agree.
[Diode.timing, result and triggered](../../../Rule30/DoubleRelayBobbinTrackFlareEchoDiodeFirst.lean)
prove the first date, recurrence and equivalence to the live two-sample
Flare trigger.

## Source examples

[Diode.live, generated, suppressed, reel and bobbin](../../../Rule30/DoubleRelayBobbinTrackFlareEchoDiodeContact.lean)
cover the following installations without modifying their inputs.

* For [Intercept](../../flare/intercept/README.md), the productive word (01)ᵐ stays
  quiet. The draining word (01)ᵐ0 first reports at 572(4m+1)+52.
  Changing just the moving probe on any generated command through
  exhaustion suppresses every report, including windows spanning the
  edit. At m = 3 the unedited first dates are 7476 for `0011` and 7488
  for the OR detector.
* For [Reel Full](../../compass_queue/flare_reel_full/README.md) every finite input
  has recurring reports exactly on exhaustion.
* For [Bobbin Two](../../flare/bobbin_two/README.md) the same equivalence holds for
  tapes with at most two ones. At station zero, `010000` first reports
  at 1361 and `001000` stays quiet forever.

The claim concerns the readout of existing installations. Their source
restrictions still apply. It leaves single-site recurrence and a sender
for arbitrary cyclic programs open.

```sh
lake build Rule30.DoubleRelayBobbinTrackFlareEchoDiodeContact
python3 -m research double_relay_bobbin_track_flare_echo_diode
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_flare_echo_diode.py
```
