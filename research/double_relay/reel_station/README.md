# A stationary NAND return with three live inputs

A single Rule 30 row returns **A, B, C to sites 3, 7, 4** every
12,228 ticks. C selects the update, then a fresh stream bit takes its
place. The complement of the returning A appears at site 1 twelve
ticks into the visit. A fixed alarm reports every high value of that
contact, with no false alarms between visits.

| C | Next A | Next B | Contact |
| --- | --- | --- | --- |
| 0 | A | ¬A | ¬A |
| 1 | NAND(A,B) | A | A ∧ B |

The [moving gate](../reel_feed/README.md) supplies the update.
A [Holly Nine flight](../../cyclic/scan_shuttle/README.md) brings it back to the
same positions. All eight initial triples work on exactly the same
western program for each stream. Sites 8 and higher are unrestricted.

## One return

Let T be a multiple of 12,228. The eight cells from site 0 have
little-endian value 35 + 8A + 128B + 16C at T. Three intermediate
codes M carry the returning pair.

| Next AB | M | Outgoing phase | Incoming phase |
| --- | ---: | ---: | ---: |
| 10 | 6 | 6 | 1 |
| 01 | 3 | 0 | 6 |
| 11 | 11 | 3 | 8 |

| Tick from T | First site | Event |
| ---: | ---: | --- |
| 11 | −1 | Four sites hold M |
| 12 | 1 | One site holds the contact |
| 23 | −12 | Outgoing phase after command 3547574 |
| 910 | −4946 | Fixed spatial word occurs exactly for phase 0 |
| 12205 | 14 | Incoming phase after the eastbound flight |
| 12213 | 11 | Command 1587 has restored M |
| 12228 | 0 | Command 771623 or 771637 has written AB and the fresh C |

The western compiler takes only the stream. Extending a finite stream
preserves the 12,228 nearest western sites per earlier visit. This
defines a computable infinite west for every computable stream. A
periodic stream admits an eventually periodic western exterior.

## Two equivalent fixed alarms

The 4,580-site [Holly Nine word](../../hidden_tile/holly_nine_countdown/hidden_tile_holly_nine_countdown.py)
starting at −4946 and the 4,096 consecutive samples at site −851
agree on **every start tick**. A match beginning at t occurs exactly
when t = T + 910 and the contact at T + 12 is high. Equivalently the
next value of A is low. This is a delayed report, and the temporal
reader needs the final sample at t + 4095.

Two samples 101 ticks apart locate the unique matching launch inside
a flight. A ten-tick blank interval excludes matches across the gap
between flights. The proof checks every t, with no timing supplied
to either reader.

## A delayed three-way causal test

Start in 100. Feed n zeros, two ones, then zeros forever. At visit
n + 1 the sites hold 101. The gate itself writes 111 for visit n + 2.
From that visit onward the contact stays high on every visit, and
the returned triple becomes 010. The first alarm starts at
12,228(n + 2) + 910.

At the generated 111 visit, change **just one** of sites 3, 7 or 4.
Each choice suppresses both alarms forever. The exact result covers
temporal words straddling the edit, including those which began before
it. The rest of the program and the unrestricted east are unchanged
at the intervention. No edits are needed during ordinary operation.

This is feedback through a bounded register. The incoming C stream
is prescribed independently of the evolving output. The construction
does not store a growing row of generated bits.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research double_relay_reel_station 100 011000
python3 -m research double_relay_reel_station 100 011000 --edit 3 C
python3 -m unittest discover -s tests -p 'test_double_relay_reel_station.py'
lake build Rule30.DoubleRelayReelStationTrial
```

The first replay finds starts 37594, 49822 and 62050. The edit removes
all three. Each run checks all complete temporal words in 73,368
consecutive samples from a single cone, and the spatial word at each
candidate tick. The all-time guarantees are proved in Lean.

The namespace is `Rule30.DoubleRelay.Reel.Station`.

* [Station](../../../Rule30/DoubleRelayReelStation.lean) proves the local commands,
  flight and full return.
* [Run](../../../Rule30/DoubleRelayReelStationRun.lean) proves the independent
  stream compiler, feedback equations and arbitrary visit substitutions.
* [Lamp](../../../Rule30/DoubleRelayReelStationLamp.lean) identifies the phased
  signals and blank interval.
* [Detector](../../../Rule30/DoubleRelayReelStationDetector.lean) proves
  `Live.heard`, `Live.detect` and `Live.answer` for arbitrary starts.
* [Trigger](../../../Rule30/DoubleRelayReelStationTrigger.lean) proves generation
  of 111, the first alarm and its recurrence.
* [Trial](../../../Rule30/DoubleRelayReelStationTrial.lean) proves `suppression`
  on the entire history for each of the three one-site interventions.
