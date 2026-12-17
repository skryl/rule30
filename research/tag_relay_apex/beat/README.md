# A seven-tick detector for the open Apex lane

At **site −884**, read consecutive ordinary Rule 30 ticks starting at
time zero. The word **0111001** occurs exactly once for phase 5. It
starts at tick 2109. None of the other fifteen phases ever produces
the word. This is the shortest word with that property at this site.

The [Apex launch](../launch/README.md) uses a common 3,967-cell
western patch with a period-101 exterior. The initial phase occupies
27–38 cells from site 0. The rest of the eastern half-line is arbitrary.
The [literal encoding](../../../Rule30/TagRelayApexStockCode.lean) uses a fixed
4,005-cell window and fills unused eastern sites with zeros.

## Why the detector works

* [Startup](../../../Rule30/TagRelayApexSensor.lean) fixes the first 662 samples
  by a light cone entirely inside the shared patch.
* After startup write `s = t − 662`. The background at the sensor is bit
  `(−164 + 10s) mod 101` of the period-101 stock. The only change
  anywhere in the sensor trace is an extra high at **t = 2115**
  for phase 5. It changes the word `0111000` to `0111001`.
* [Early observations](../../../Rule30/TagRelayApexChecks.lean) verify each
  sample until the pulse joins the traveling lane. The proof uses
  [intermediate width bounds](../../../Rule30/TagRelayApexVertical.lean) for
  six-bit boundary certificates and [light cones](../../../Rule30/TagRelayApexGuard.lean)
  between checked prefixes. The [lane theorem](../../../Rule30/TagRelayApexBeat.lean)
  handles all later times. The adjacent stock cell masks the one
  changed sample from all sites farther west in the launch frame.
* [Detection and minimality](../../../Rule30/TagRelayApexSeven.lean) check the
  startup, the seam and one period of the quiet reference. Every
  six-tick window containing the extra high already occurs in the
  shared startup, at one of ticks 436, 498, 532, 533, 553 and 557.
  Every shorter window is contained in such a six-tick window or
  already agrees with the reference.

This all-time word test applies to the open lane. A receiver installed
farther west changes later background samples. The bounded
`Corridor.hears` theorem still covers the phase-5 pulse on that lane.
Reading a stored phase does not determine that an arbitrary queue is
empty. The tag transition must assign the empty state to phase 5.

## Replay

Run `python -m research tag_relay_apex_beat --right 01100101 --end 3000` to compare
every sample for every phase with the reference. The underlying row
evolves without edits. The [tests](../../../tests/python/tag_relay_apex/test_tag_relay_apex_beat.py)
also exercise the scalar implementation and check shorter words.
