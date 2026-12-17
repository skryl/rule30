# Two live bits return to a Trio station

Both data cells of an [eleven-cell Trio](../../forward_loom_braid/trio/README.md)
can now be written by the preceding data. An arbitrary function of two
bits can be selected separately for each output. The same western
instruction tape works for the four initial pairs and every eastern
continuation. No edits occur during ordinary operation.

## A physical cycle

A station at J has word `400 + 1024A + 64B + C`, low bit to the
west. With C high, the instruction `0231` maps `(A,B)` to
`(A XOR B,A)`. Each round lasts 157 ticks and moves 75 sites west.
Here is the unedited run on 01.

| Tick | A site | B site | Pair |
| ---: | ---: | ---: | --- |
| 0 | 10 | 6 | 01 |
| 157 | −65 | −69 | 10 |
| 314 | −140 | −144 | 11 |
| 471 | −215 | −219 | 01 |
| 628 | −290 | −294 | 10 |

A change at site −69 alone on tick 157 makes the pair on tick 314
read 01. The changed pair takes another three-step cycle forever.
The physical B slot receives old A on each step. After two steps
the A slot contains old B. Both bits therefore visit both lanes
infinitely often. The motion of the station continues west.

```sh
python3 -m research cyclic_scan_twin 01
python3 -m research cyclic_scan_twin 01 --flip 1 b
python3 -m research cyclic_scan_twin 11 0213 1230 0231
```

A four-digit instruction lists outputs on 00, 01, 10, 11 in that order.
Each digit is the new pair treated as a binary integer. Thus `0213`
swaps the two sites and `1230` adds one modulo four. There are 256
simultaneous pair updates, including 24 reversible ones.

## How the two writes are made

At tick 18 a 25-cell command of value 10527612 converts inputs 00, 01,
10, 11 into [five-state](../../../Rule30/TwoFiveDevice.lean) packets 0, 4, 1, 3
at J−7. Ten 13-tick operations implement the desired table with
output indices 0, 3, 1, 4 for pairs 00, 01, 10, 11 respectively. The
third packet index 2 is never required at the two boundaries. At
tick 148 the resulting packet at J−67 enters a 17-cell command 130716.
It restores a Trio station at J−75 in nine ticks. Toggling the low bit
of this last command selects C=0 for a subsequent three-input read.

A separate **17-tick** family consumes 26 cells and moves only nine
sites west. For example command `17548493 XOR S` takes all eight ABC
inputs and outputs `(A XOR B, B AND C, S)`. With C high, the eight
modes perform the maps

```text
A' = A XOR m[1 if B else 2]
B' = B XOR m[0]
```

where m is the mode number in binary. Mode 3 increments and mode 5
decrements the physical two-bit integer modulo four. The short family
preserves the order of the two channels up to complements on B.

## Scope and verification

```sh
lake build Rule30.CyclicScanTwinCycle
python3 -m unittest discover -s tests -p test_cyclic_scan_twin.py
```

The Lean modules `CyclicScanTwin*` prove the finite scalar cones and
protection of all future instructions. `Twin.simultaneous` restores
any requested control suffix. `Twin.all` iterates arbitrary pair maps
on one orbit. `Twin.Periodic.west` gives a common eventually periodic
western exterior for eventually periodic controls. `Twin.limited`
permits blank exteriors around any finite program. `Twin.resume`
handles changing either or both generated bits on any round, and
`Twin.reread` gives the exact later cells in the cycle above. The
tests include all four inputs to every map on raw Rule 30 orbits.

The computation writes two data bits per round. It stores two live
bits in total, plus the prescribed third input. There is no growing
queue here. The program and its clock remain fixed before the run.
