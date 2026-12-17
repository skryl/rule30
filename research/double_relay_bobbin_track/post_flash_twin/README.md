# Repeating a generated bit with identical arrival times

A single raw bit controls **which of two pulses** moves west forever
in Rule 30. Both pulses arrive at the same times. At every station the
first two consecutive lows announce the message. Ten ticks later
the same physical site carries the data bit, complemented at alternate
stations. The western background alone sustains the transmission.

A moving observer can recover the bit after missing any finite portion
of the experiment. Its state at a stop consists of an alternating bit
and a data register. It needs no absolute clock, station index, input
length, calibration signal or list of future appointments.

## Guard and propagation

Place the ordinary period-143 [Flare](../../compass_queue/flare/README.md) background
west of `s = 9 + 13n`, with phase 47 at s. Put `000111101000` at sites
s through s+11, or 376 packed low site first. Let the raw bit at s+12
be b. Every higher site is unrestricted.

After 11 ticks, both alternatives release. At tick 37, the ten sites
beginning at s−13 contain 800 when b is low and 320 when b is high.
[Ready.emit](../../../Rule30/DoubleRelayBobbinTrackPostFlashTwin.lean) checks
thirteen-bit prefixes with both possible eastern extensions at every
tick. [Cut](../../../Rule30/CompassQueueFlareCut.lean) then swaps the two
profiles every 26 ticks as they move 13 sites west. The result for
every natural m is

| Site | First vertical 00 starts | Payload tick | Raw payload |
|---|---|---|---|
| 2−13m | 27 + 26(n+m) | 37 + 26(n+m) | b XOR parity(n+m) |

These are first arrivals, so even an unlimited, adversarial eastern
continuation cannot replace the message or create an earlier pair.
At n = 0, sites 2, −11, −24, … receive b, its complement, b, … at ticks
37, 63, 89, … . The corresponding Lean theorem is
[Ready.packet](../../../Rule30/DoubleRelayBobbinTrackPostFlashTwinRead.lean).

## A clock-free late start

The mounting below chooses n even. Start the observer at any date.
Wait for any high on [Flash](../post_flash/README.md)
at sites −5, −4, −2 and 2. On a high, reset the parity bit to zero and
begin the [Age](../post_flash_age/README.md) walk.

* At the current site sample ticks 0, 1 and 10 of a 25-tick interval.
  If the first two samples are low, store the third XOR the parity bit.
* Remain in place through offset 12, then move one site west per
  tick for thirteen ticks. Toggle the parity bit and repeat.

Let L be the first 00 start at site 2 and t the chosen wakeup.
Every wakeup satisfies t ≥ L+1. At stop m, the observer tests the
pair beginning at `t+25m`. Its last write is at stop `t−L`, exactly
when the two times agree. Later stops are too early. At that last
write the two alternating polarities cancel, leaving b forever. No
absolute time or final-write marker enters the transducer. Earlier
writes may be incorrect. This is eventually stable output from an
external mobile observer. The repeated physical data are present on
the underlying orbit independently of the observer.

## A real cyclic-tag write

[Twin.Bridge](../../../Rule30/DoubleRelayBobbinTrackPostFlashTwinBridge.lean)
uses the program `(0,1,001)` and the two strict boundary histories
from [Penta Bridge](../../penta/bridge/README.md). On input `10` the first command
writes a zero. On `01` the second command writes a one. Command two
reads the resulting singleton b, with commands numbered from zero.
The first tape then empties and the second enters a cycle.

| Physical event | Tick | Sites |
|---|---:|---|
| The only input-dependent initial segment | 0 | 230926 through 230954 |
| Generated singleton | 2776 | 233702 |
| Guard and incoming bit | 7163 | 229303 through 229315 |
| First vertical 00 starts | 465778 + 26m | 2−13m |
| Raw b XOR parity(m) | 465788 + 26m | 2−13m |

The two initial rows agree outside those 29 sites. The optional
diagnostic flips only the generated singleton, directly after reading
it. This complements **every** payload on each branch while retaining
all arrival times. [TwinMovie](../../../Rule30/DoubleRelayBobbinTrackPostFlashTwinMovie.lean)
proves the physical movie claim. The proof uses an auxiliary preimage
to compare earlier western cells. The replay edits just the stated cell.

[TwinDock](../../../Rule30/DoubleRelayBobbinTrackPostFlashTwinDock.lean) supplies
an appointment adapter. It uses the two boundary rays strictly before
the incoming bit. The Bridge installation still needs a finite western
strip designed for that particular contact. Its replay starts the patch
at site 167280. The twelve-cell figure applies to the guard on the
contact row. The unbounded reuse here repeats one physical message.
There is no second independently generated message, no recurring
Rule 30 implementation of the external walker and no universality
claim.

## Verification and replay

The namespace is `Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin`.
See `Ready.restart`, `original`, `reversed`, `Bridge.issue`,
`Bridge.causal` and `Bridge.verdict`.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostFlashTwinBridge
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_flash_twin.py
python3 -m research double_relay_bobbin_track_post_flash_twin --full
```

The full replay uses the repository's `orbit_fast` when available.
It scans the origin from zero through its first Flash at 465779,
checks the first 32 payload copies and starts a separate 400-stop
walk at tick 465970 with the wrong data bit. Measured AVX-512 results
are below.

| Input | Flip at 2776 | Wake | Writes | Last stop | Final value |
|---|---|---:|---:|---:|---:|
| 10 | no | 465970 | 57 | 192 | 0 |
| 10 | yes | 465971 | 58 | 193 | 1 |
| 01 | no | 465971 | 58 | 193 | 1 |
| 01 | yes | 465970 | 57 | 192 | 0 |
