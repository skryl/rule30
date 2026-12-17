# A live Hub result selects a first-empty date

One installation accepts all scan words of a given length. The bit
computed by [Duet, Braid and Relay](../scan_hub/README.md) determines
whether a stationary cyclic-tag receiver empties one lap earlier or
later. A separate veto keeps the receiver working forever. The first
empty command and two fixed detectors are checked from tick zero,
including all the preparation time. An ordinary run has no edits.

## Two runs on the same western tape

```sh
python3 -m research cyclic_scan_tempo 1
python3 -m research cyclic_scan_tempo 0
python3 -m research cyclic_scan_tempo 1 --edit timing
python3 -m research cyclic_scan_tempo 0 --edit veto
```

The example uses three Duet pins `101`, one Braid XOR with 1, then
Relay NOR with 0 and Relay Keep. The two inversions cancel, so the
timing bit is the original scan result. Each argument digit gives
the first bit of a scan pair with second bit zero. The result is
true if any such first bit is high. There are 3,492 links for one
pair. The same 533-periodic and 26-periodic exteriors and all the
same western controls serve both inputs.

| Input | Timing at tick 14,623 | Packet | First 01 at 0 | First empty and first 00100 ending at −11 | First 00 ending at −26 |
| --- | --- | --- | --- | --- | --- |
| 1 | 1 | 14,672 | 465,140 | 465,160 | 465,201 |
| 0 | 0 | 14,685 | 465,153 | 465,173 | 465,214 |

The [13-tick Meter](../../watch_head_canal/meter_thirteen/README.md) displays
`1 → 11 → 1` on earlier laps. Starting at the first 01 it displays
`1 → 10 → 0 → ε` with offsets 0, 7, 13 and 20. A veto instead
keeps every lap on the former cycle, excluding both alarms forever.

## Where the timing information enters

All integers use bit zero at the western end. Let m count scan pairs,
a count Duet pins, g count Braid gates, and k count Relay rounds.
The timing panel is ready at

```text
s = 213 + 14297m + 9a + 16g + 29k + 4 + 8
n = s mod 34 + 8 floor(s/34) + 8 + 26(extension + 1) + 15
d = 41n
```

At s−8 the raw outlet at d+32 holds the complement of the Hub result,
with the 16 bits `4610` immediately to the west. Every eastern tail
is allowed. All 256 assignments of outlet and seven more cells give
the same lower boundary pairs `23230300`. After eight ticks the
occupancy at d+24 is the Hub result. The rest of the installation
uses this layout.

| Sites at s | Value |
| --- | --- |
| Through d | Canal at phase 1 |
| d+1 through d+23 | `0x324b51 + 32*veto` |
| d+24 through d+31 | `u + timing`, with u in {10,70,106,234} |
| From d+32 on | Free |

The table check treats both timing assignments on **every** listed
suffix. A one-site flip at d+24 changes the date in either direction.
Changing d+32 at s−8 has the same effect. Changing d+6 at s cancels
or enables the release, preserving the chosen date. No other cell is
adjusted on these diagnostic copies.

With veto clear the first spatial 01 at d comes with the ordinary
16-cell Canal packet `0x0adb` after 49 ticks for a high timing bit
and 62 for a low bit. Delivery takes another 129n ticks. The extra
lap survives all the way to the two stationary detectors. With veto
set, the low eleven panel bits enter a closed quiet set in three ticks.
The proof covers arbitrary future eastern material. It also excludes
an alarm during preparation by reconstructing the needed western
clock from the panel, including on the spliced histories.

## Checks and limits

```sh
lake build Rule30.CyclicScanTempoAssign
python3 -m research cyclic_scan_tempo --lean | diff - Rule30/CyclicScanTempoTable.lean
python3 -m unittest discover -s tests -p test_cyclic_scan_tempo.py
```

The Lean modules `CyclicScanTempo*` prove the finite sender certificates,
the arbitrary-length board, both exact first dates, persistent silence,
and the intermediate single-cell interventions. `Tempo.encoded` supplies
the periodic exteriors. `Tempo.repeated` also accepts the repeated
generated scans in [Echo](../scan_echo/README.md). The Python replay
samples the raw orbit on every detector tick through the later alarm.
Its veto check is finite. The proof of perpetual silence is in Lean.

The chain length and the two possible release dates are fixed in
advance. Only the choice of date comes from the live result. The veto
in the initial row is an installation parameter. This does not yet
produce arbitrarily many possible dates at one installation or a
general cyclic-tag halting detector.
