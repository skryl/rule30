# Rewriting a changing queue at three fixed sites

One fixed Rule 30 program repeatedly writes a complete cyclic tag
queue at **−69 through −67**. Read east through the first one,
including that one. The queue length cycles through **1, 3, 2**.
All sites after the first one are padding.

The single appendant is **001**. The three tapes form a closed orbit.

| Tape | Rule 30 cells | Pop | Append | Next tape | ABC |
|---|---|---|---|---|---|
| 1 | 110 | 1 | 001 | 001 | 111 |
| 001 | 001 | 0 | Empty | 01 | 011 |
| 01 | 011 | 0 | Empty | 1 | 101 |

A diagnostic substitution of any tape for another at a generated
row changes **every subsequent tape**. Five of the six directed
substitutions need only one changed cell. The site carrying the
current head, −69, also controls the stationary detector.

## Installation and alignment

Use the [Station](../reel_station/README.md) with all incoming
C bits high. For the initial queue, use ABC in the table, encoded by
the low eight bits of 35 + 8A + 128B + 16C on sites 0 through 7.
Every input shares the western program. The eastern continuation
is arbitrary. [History](../../../Rule30/DoubleRelayReelStationRewriteHistory.lean)
proves a common eventually periodic western tail with the sum of
transient and period bounded by 2^24456 beyond site −12229.

For step j write T = 12,228j. The first tape appears at tick 154.

* At T+154 the eight cells from −74 are **01100** followed by the
  three cells in the table. This is the same physical window as
  [Joint](../reel_station_joint/README.md), with a different control
  stream. The two consecutive 0110 flags encode the singleton 1.
* At T+270 the selected word enters a Holly flight. At T+12,205
  it reaches sites 20 through 23 as **0110**, **1000** or **0100**
  in table order. The return installs the successor ABC at T+12,228.
* At T+12,382 the next tape is available at the original three
  sites, with the same western program.

The theorem `successor` in
[Loop](../../../Rule30/DoubleRelayReelStationRewriteLoop.lean) starts at the
tape row itself. A legal slot includes the surrounding physical
context. Three bits in an arbitrary row do not suffice. The output
is another legal slot under exactly 12,228 ticks of ordinary Rule 30.
No computation of a source transition is needed between visits.

## Substitutions at the generated row

Replace only the indicated cells at any T+154. The initial row and
all previous rows are identical in the two histories. The primary
program always has phase zero.

| Original → replacement | Sites to toggle | Payload afterwards |
|---|---|---|
| 1 → 01 | −69 | 010 |
| 1 → 001 | −69, −68, −67 | 001 |
| 01 → 1 | −69 | 111 |
| 01 → 001 | −68 | 001 |
| 001 → 1 | −69 | 101 |
| 001 → 01 | −68 | 011 |

For example the last substitution preserves the zero head. It
shortens the next queue from 01 to 1 and makes the next command
append. Replacing all three cells with any canonical payload from
the first table also works, even at an already modified legal slot.
The proof covers those canonical writes and the specific shorter
writes above. Arbitrary changes to padding are outside its scope.

[Slot](../../../Rule30/DoubleRelayReelStationRewriteSlot.lean) verifies the
changed sites. [Route](../../../Rule30/DoubleRelayReelStationRewriteRoute.lean)
checks each legal combination in the original physical context.
The two cells on a moving cut agree through the next twelve ticks.
The edited flight therefore keeps the remaining control program.

## Continuous recognition

[Detect](../../../Rule30/DoubleRelayReelStationRewriteDetect.lean) and
[History](../../../Rule30/DoubleRelayReelStationRewriteHistory.lean) give the
same start times for the spatial and vertical detectors, for ordinary
runs and any one of these substitutions. Exactly the ticks T+910
with a **1** at site −69 at T+154 qualify. The spatial detector
uses 4,580 cells from −4946. The vertical one uses 4,096 successive
samples of −851. Both are tested at every tick, including windows
crossing a write. The detector marks the **append**. None of these
three tapes ever empties.

[Alternate](../../../Rule30/DoubleRelayReelStationRewriteAlternate.lean)
also verifies a second cyclic tag reading of canonical packets.
Read −67 as the head, −68 as a continuation bit and −69 as a
second bit when present. The resulting cycle is **1 → 10 → 01 → 1**
under appendants **10**, **1**, and empty. This reading encodes phase
in the same cells. A canonical substitution can therefore change
both phase and tape in this alternate program.

The primary system stores one moving one and at most two preceding
zeros. Its possible full tapes have only three states. The alternate
system also has three reachable configurations. Both exhibit real
physical feedback, with no proof of independent unbounded storage
or a universal execution.

## Verification

```sh
make orbit_fast preload_fast
lake build Rule30.DoubleRelayReelStationRewriteAlternate
python3 -m unittest discover -s tests -p 'test_double_relay_reel_station_rewrite.py'
python3 -m research double_relay_reel_station_rewrite 1 --rounds 7
python3 -m research double_relay_reel_station_rewrite 1 --edit 1 01 --short
```

The ordinary replay samples a single cone before checking either
source. A diagnostic run first samples the original three sites to
identify the specified change. It then replays the same initial row.
The column comparison is continuous. The replay checks the spatial
pattern at launch times and Lean checks it at every tick.
