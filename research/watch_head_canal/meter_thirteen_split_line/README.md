# Two generated arrival times on one return line

The [Split sender](../meter_thirteen_split/README.md) runs
the cyclic tag program **(0, 1, 01)** on input **a1b0**. Add ten
constant cells and place the sender at **D = 533(n+1)** for any
nonnegative n. Its two possible first-empty dates now reach a fixed
detector at site −3. The detector checks for **1001 in four successive
readings**. It needs neither the distance nor a tape decoder.

| Input | First empty command | First local 1001 ends | First packet at D−41 | First 1001 ends at −3 |
| --- | --- | --- | --- | --- |
| 0100 | Never | Never | Never | Never |
| 1100 | Never | Never | Never | Never |
| 0110 | 11 | 21 | 142 | 21 + 1677(n+1) |
| 1110 | 14 | 34 | 155 | 34 + 1677(n+1) |

These are four ordinary Rule 30 runs. They share the same distance,
padding and clock. The later run first produces a live lap and then a
stop, with the same 13-tick difference visible at every station.

## Layout and propagation

Use the phase-11 [Canal background](../overview/README.md) through D.
Sites D+1 through D+26 contain the following word, low bit first.

```text
0x28e8036 | ((1-a) << 11) | (b << 7)
```

The row from D+27 onward is arbitrary. A station here is a position
on the existing periodic field. No additional cells are installed at
individual station positions. On either halting run, at each
**d = D − 41(j+1)** for j ≥ 0 the first spatial 01 at d and d+1
occurs at **142 + 13a + 129j**. At that tick d+1 through d+16 contain
the regenerated word `0x0ADB`. The first 13(n+1) such crossings
take the signal through d = 0.

The [Link receiver](../meter_thirteen_link/README.md)
samples site 2 on ticks 8 + 13k. If T is the remote arrival time in
the table, its first sampled high occurs at T−13 and its first spatial
01 at T−8. The local views yield `1 → 01 → 1` on earlier laps, then
`01 → 1 → 0 → ε`. Both endless runs stay on the earlier lap forever.

## Causal checks

The fourth command leaves only generated symbols. The first optional
slot holds 0 when D+8 is low. Its second optional group holds 01 when
D+6 is low. On diagnostic copies only, change one cell at tick 4 and
then let Rule 30 evolve freely.

* On 0110, lower D+8 to insert the optional 0. The complete sender
  tape now matches 1110 from command 4. Every packet is 13 ticks
  later. Site −3 matches the ordinary 1110 run at every tick through
  its first 1001 even if the two eastern tails differ.
* On either positive input, raise D+6 to remove the optional 01.
  The receiver then continues forever with no alarm.

The tape result covers all 16 assignments in Split. The positive
remote delivery proof here covers the two unchanged positive runs
and the one delayed copy. In particular the reverse edit has no such
guarantee. The two unedited choices already give distinct dates.
The range of distances is unbounded, while the sender has four
inputs and just two finite first-empty dates. This leaves an
arbitrarily late decision on a general queue open.

## Reproduction

```sh
python -m research watch_head_canal_meter_thirteen_split_line
python -m research watch_head_canal_meter_thirteen_split_line --delay --n 4
python -m research watch_head_canal_meter_thirteen_split_line --data 11 --veto
python -m unittest discover -s tests -p test_watch_head_canal_meter_thirteen_split_line.py
python -m research watch_head_canal_meter_thirteen_split_line --lean | diff - Rule30/WatchHeadCanalMeterThirteenSplitLineTable.lean
lake build Rule30.WatchHeadCanalMeterThirteenSplitLineResult
```

The runner checks finite windows, reading the physical detector
before checking the source tapes. [Write](../../../Rule30/WatchHeadCanalMeterThirteenSplitLineWrite.lean)
proves the three tick-4 rows. [Send](../../../Rule30/WatchHeadCanalMeterThirteenSplitLineSend.lean)
checks both possible fresh eastern bits at every step and proves
the first packet at every station by induction.
[Route](../../../Rule30/WatchHeadCanalMeterThirteenSplitLineRoute.lean)
proves the first high and the receiver behavior.
[Result](../../../Rule30/WatchHeadCanalMeterThirteenSplitLineResult.lean)
proves the alarm equivalence, silence, and one-cell delay comparison.
