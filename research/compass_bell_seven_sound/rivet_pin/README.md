# One exposed bit controls a stationary 13-tick clock

Choose any Rule 30 source row `x`, a site `d`, a time `t` and a
distance parameter `n ≥ 0`. There is an initial row whose sites
**−3 through 0** ever read **0010** exactly when the source bit
at `(d,t)` is high. The word marks the first missing high of
the local [Reef](../rivet_reef/README.md) oscillator.
The one-site vertical test **00100 at −11** has the same answer.

The preparation preserves the entire source above and including
a moving boundary, through the chosen time. At time `t`, the
actual sampled cell determines both outcomes. **Every cell to
its east is unrestricted**, even its immediate neighbor. A
one-cell flip at that instant reverses both outcomes regardless
of that continuation. This diagnostic keeps every preceding row
unchanged. The ordinary run uses only Rule 30.

[Pin.solve](../../../Rule30/CompassBellApertureSevenSoundPortRivetPinSignal.lean)
gives the construction and both equivalences. The time and site are
parameters of the initial layout. No timing information goes to
either alarm. An unknown future time of exhaustion would still have
to be selected autonomously to use this as a general halting test.

## Physical layout and times

Write

```
h = t + 34 + 13(n+1)
b = 41h
m = b + 34
F = t + 38 + 129h = 13(10(t+34) + 129(n+1)) + 4.
```

For every `0 ≤ u ≤ t`, source site `i ≥ d − t + u` is reproduced
at site `i − d + m`. In particular `m` at time `t` holds the
sample. Below `m` the row at that time contains a fixed panel.
Here and below the least significant bit occupies the lowest site.

* Sites `b−30..b+33` carry `0x13010637d00b11cd`.
* The remaining west is fitted to leave phase six of the Canal
  through site `b` and a zero at `b+1` after 32 more ticks.
* At that instant, starting at `b+1`, a high guarantees 21 bits
  `0xaf366`, and a low guarantees 18 bits `0x105ac`.
  The [masked recurrence](../../../Rule30/CompassBellApertureSevenSoundPortRivetPin.lean)
  tracks which cells are forced even with completely unknown
  higher sites. For an OR, one known high suffices.
* A high sends the standard 16-bit `0xadb` packet at time `t+37`.
  It travels 41 sites west every 129 ticks. A low enters a
  permanent lock at time `t+39`.
* Phase eight at `t+34` forces the earlier western field by the
  [predecessor lemma](../../../Rule30/WatchHeadCanalEarlier.lean). This
  excludes all early arrivals and fixes the initial phase-eight
  medium through site `533(n+1)`, independently of the source.

The first missing beat and first horizontal word occur at **F**
on high. The vertical word first ends at **F+19**, when the
[receiver queue](../../watch_head_canal/meter_thirteen/README.md) empties.
On low the clock ticks forever and neither detector ever fires.

## What the installer does

[Pin.sample](../../../Rule30/CompassBellApertureSevenSoundPortRivetPinInstall.lean)
translates the source and inverts its lower boundary for `t` steps
to place the panel. This uses a finite triangular region of the
source, up to time `t−1`. The prescribed panel is independent of
the answer, though the underlying initial cells may depend on the
source data. Two different source preparations can therefore differ
at more than the pin. At `t=0` a literal one-bit input change in
the initial row suffices, even with unbounded distance. The
[diagnostic history](../../../Rule30/CompassBellApertureSevenSoundPortRivetPinHistory.lean)
also gives a one-cell test at any chosen submission time.

This is a new panel on the Canal. The western preparation differs
from [Rivet Free](../rivet_free/README.md). It
does not settle unlimited delay for that specific preparation.

## Raw replay

```sh
python -m research compass_bell_aperture_seven_sound_rivet_pin 1
python -m research compass_bell_aperture_seven_sound_rivet_pin 01101 --site 3 --time 7 --tail 101
python -m research compass_bell_aperture_seven_sound_rivet_pin 01101 --site 3 --time 7 --tail 101 --flip
python -m unittest discover -s tests -p '*_rivet_pin.py'
```

The first example loses the high at 6101 and first completes the
vertical word at 6120. The second loses it at 7011 and completes
the word at 7030. The third stays quiet. The finite replay checks
an exact cone. The all-time low result uses the Lean lock proof.
