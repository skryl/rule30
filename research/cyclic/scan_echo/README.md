# Scanning a generated tape again

For **every finite binary input** to the cyclic tag program `(11,00)`
and **every chosen finite depth K**, a single Rule 30 orbit supplies
K+1 complete scans of generated tapes. Each pass uses one stationary
column. The entire next tape is present simultaneously **after** all
previous reads and **before** any new ones. The last reader is at site
0 for every K ≥ 1 and every length on the main board.

The [previous scan](../scan/README.md) exposed a second output in each
record. Here the corresponding second tape can be read in full, and
the first generated high letter physically controls the occupancy of
its block on **all** subsequent scans. A diagnostic edit demonstrates
this effect with no changes to the receiver. The ordinary orbit needs
no edits.

## Example

Use `1011` and depth 3. The first generated tape is `111100`.
Its two `11` slots each make `1100`. The final `00` adds nothing.
The next tape grows to eight bits and remains a source cycle.

| Scan | Fixed site | Full storage tick | Ordinary column reads | Reads after one edit on scan 0 |
|---|---:|---:|---|---|
| 0 | −84458 | 27 | 111100 | First high in the last record toggled |
| 1 | −56304 | 30391 | 11001100 | 1100 |
| 2 | −28152 | 58543 | 11001100 | 1100 |
| 3 | 0 | 86695 | 11001100 | 1100 |

The edit flips site −84458 at tick 16330 on a separate copy.
The next bit at that site stays one. The block written one more tick
later disappears. The earlier block stays present and all later
readers see exactly the shorter tape. In another ordinary experiment
`0101` generates `0000`, then empty. The stationary alarm reports.
On ordinary `1011` the alarm remains silent forever.

## Geometry

Let m count input pairs, rounding up. Pad a missing low bit by zero.
Prepend d = Km blank pair records to the physical installation and put
n = d+m. This uses only the input size and requested depth. The
original records and receiver are the [same as before](../scan/README.md).
The active pulse must cross the extra records. Ahead of that pulse,
the data circulate with period 17 in coordinates moving right at speed
one. The prepared delay provides enough time for all the scans.

Scan 0 uses x = −2−14076d. For each original pair i = 0,...,m−1 define

```text
tᵢ = 221n + 14076i + 486
jᵢ = x − tᵢ
```

Ray j at tick t means ordinary site j+t. For input pair (a,b), the
following are exact cell values in increasing site order.

| Event | High slot | Low slot |
|---|---|---|
| Tick 0 at the sites of the first write | 0110 | 010 |
| Tick 27 on rays jᵢ and jᵢ−935 | a10a | 00b |
| Arrival at x | a10a at tᵢ | 00b at tᵢ+935 |
| Occupied dates at x | tᵢ, tᵢ+1 for a=1 | tᵢ+935, tᵢ+940 for b=1 |

A high slot therefore contributes `11`, and a low slot contributes
`00`. Two ticks after the first high arrival, the cells at x+2
start `aa00`. The occupancy bit a is on the original moving ray.
When occupied, the three cells just west of this bit read `001`.
Together these give `1100` for even inputs or `0011` for odd inputs,
as required by the phase of the tag program. The same ray controls
either interpretation. Every low slot erases on the second source pass.

For pass s = 1,...,K put o = sm. Its complete storage tick is
F = 221n+14076o+471. Its stationary site is X = x+14076o+2.
The same blocks are present on row F at their respective moving rays.
At u = tᵢ+14076o+2 the bit at X controls occupancy. On an occupied
slot the literal column samples at X are as follows.

| Source phase | Offsets from u | Samples |
|---|---|---|
| Even | 0, 2, 6, 9 | 1100 |
| Odd | 1, 6, 7, 8 | 0011 |

The previous scan finishes strictly before F−371. The new one starts
after F. No preceding tape is still being read while its successor is
being scanned. These times and masks describe representation. They
never control the Rule 30 evolution or the verdict.

## Checked results

* [Write](../../../Rule30/CyclicScanEchoWrite.lean) proves the actual initial
  cells, writes, two consecutive high reads and immediate rewrite.
  [Read](../../../Rule30/CyclicScanEchoRead.lean) verifies both serial phases.
* [Rounds](../../../Rule30/CyclicScanEchoRounds.lean) proves the complete tapes,
  timing and tag transitions. [Heads](../../../Rule30/CyclicScanEchoHeads.lean)
  gives `Sequence.head` for the raw bit of each individual source step.
* [Machine](../../../Rule30/CyclicScanEchoMachine.lean) gives `Echo.chain` on the
  finite patch between periods 2 and 26, and `Echo.metered` on the
  [stationary Meter variant](../scan_canal/README.md). The latter translates
  all readers by the common shift of that board at size n. The former
  checks site −13 for `0001000`. The latter checks site −26 for `00`.
  Both detectors run at all times and work at every chosen depth.
* [Edit](../../../Rule30/CyclicScanEchoEdit.lean) and
  [Delete](../../../Rule30/CyclicScanEchoDelete.lean) prove the single-site
  intervention. For every input whose last pair has high one,
  [Echo.delete](../../../Rule30/CyclicScanEchoHeads.lean) proves the exact later
  tapes, including all earlier blocks, after the change at the final
  high read. That edited packet need not be legal. The later low slot
  of the **first** pass can be disturbed. There is no claim about the
  ultimate alarm on this diagnostic trajectory.

The depth is chosen in advance. After the second tape, later scans
refresh and read the same circulating source cycle. They do not form
a new bank of independently replaceable records each time. The method
uses more stationary readers and delay material as K grows. A bounded
set of readers operating through an unbounded number of evolving
tapes on a fixed installation is still missing. This program has a
decidable halting criterion.

## Replay

```sh
lake build Rule30.CyclicScanEchoHeads
make orbit_fast hidden_tile_pin
python3 -m research cyclic_scan_echo 1011 --depth 3
python3 -m research cyclic_scan_echo 1011 --depth 3 --delete
python3 -m research cyclic_scan_echo 011 --depth 2
python3 -m research cyclic_scan_echo 01 --depth 1 --meter
python3 -B -m unittest discover -s tests -p test_cyclic_scan_echo.py
```

The runner samples all potential slots and both occupied and vacant
crossings on one cone, then compares against the ordinary tag
transition. The optional diagnostic samples the original site just
before toggling it. The finite replay checks every detector tick
through its printed horizon. Permanent exclusion uses the Lean proof.
