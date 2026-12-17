# A one-cell carry changes a stationary alarm

One initial bit at site 7 chooses whether to add one to a binary word.
The same fixed detector works for every width. All digits are read
least significant first. No later edit is part of the computation.

From the repository root, build the native helpers and compare these runs.

```sh
make orbit_fast preload_fast
python3 -m research penta_toll_swift_switch 1 --carry 1 --depth 11
python3 -m research penta_toll_swift_switch 1 --carry 0
python3 -m research penta_toll_swift_switch 1 --carry 1 --flip 1
python3 -m research penta_toll_swift_switch 10 --tail 0 --quick
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_switch.py'
```

| Input | Initial carry | Later diagnostic edit | Generated digits | Alarm starts in the replay |
| --- | --- | --- | --- | --- |
| `1` | 1 | None | `01` | 358,920 and 497,994 |
| `1` | 0 | None | `10` | None |
| `1` | 1 | Flip the returned bit at tick 208,611 | `00` | None |
| `10` | 1 | None | `010` | None |

The first two initial rows differ only at site 7. The third run starts
on the first row. The optional edit changes a bit produced by the
preceding digit. The replay samples site 7 immediately before the
change. Site 5 receives the new value two ticks later.

## Follow one digit

Each digit takes three turns of 69,537 ticks. The last digit is an
extra literal zero. It converts overflow into a sum bit at the same
site as every other sum.

| Tick relative to the start of a digit | Physical observation |
| --- | --- |
| 0 and 2 | The carry at site 7 reaches site 5. |
| 69,538 | Site 5 emits the input digit. |
| 69,539 | Site 5 emits the sum. Site 3 emits the outgoing carry. |
| 139,074 | Site 4 holds the sum. Site 5 holds the complement of the carry. |
| 139,075 and 139,076 | Site 5 emits the complement of the sum. Site 3 emits the carry. |
| 208,611 | The next digit receives the carry at site 7, or the terminal circuit receives the last sum at site 4. |

After loading ends, site 5 toggles each turn. The stored last sum
continues to enter the NAND and XOR gates at that site. For a word
of length `n`, the detector fires exactly at ticks
`208611 n + 150309 + 139074 m` for all nonnegative `m` if the initial
carry and all input bits are one. Otherwise it never fires. The test
can use one fixed spatial word or 39 fixed samples of site −5,590.
The default replay scans every complete temporal window and checks
the spatial word at each potential launch. The `--quick` option skips
the temporal scan.

The finite replay loads only the part of the western row needed by
the sampled light cones. The proofs allow an arbitrarily late listener.
For each literal word both switch settings share a western background
with an eventually periodic tail. That background can vary with the
word. The variable commands select the input digits, without carrying
a computed answer or a history.

## What the proofs establish

* [The stationary program](../../../Rule30/PentaTollSwiftWakeSwitch.lean)
  and [its raw cells](../../../Rule30/PentaTollSwiftWakeSwitchCells.lean)
  implement addition including overflow for every finite word.
* [The all-time detector](../../../Rule30/PentaTollSwiftWakeSwitchAlarm.lean)
  takes the generated last sum as a permanent operand.
  [The relay proof](../../../Rule30/PentaTollSwiftWakeSwitchRelay.lean)
  shows that when the remaining digits are all ones, flipping only
  the returned bit reverses every later eligible report.
* [The installation](../../../Rule30/PentaTollSwiftWakeSwitchInstall.lean)
  gives a finite encoding for each word. The same runs also have
  arbitrarily high moving digits. For each digit above the lowest,
  both triples `(w,0,0)` and `(w,0,1)` actually occur with one common
  `w`. The next tick produces `w` or its complement one site west
  of that digit. See [availability](../../../Rule30/PentaTollSwiftWakeWest.lean),
  [the common operand](../../../Rule30/PentaTollSwiftWakeWestRank.lean)
  and [the local gate](../../../Rule30/PentaTollSwiftWakeWestGate.lean).
  The `--depth` check samples this gate on the unedited row.

The stationary circuit makes a single pass over the input and then
keeps one overflow bit live. Repeated arithmetic on the entire stored
output word and a universal program remain open.
