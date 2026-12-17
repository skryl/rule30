# Three serial writes in one stationary return

A Holly station now accepts **three independently editable bits on the same
flight**. The program can specify any of 256 Boolean functions for each
contact. Each function reads the three bits in the packet at that moment.
The first accepted bit can affect both subsequent decisions. The next
flight receives all three accepted bits in order.

| Ordinary tick after launch | Site | Packet just before the write | Packet just after the write |
| ---: | ---: | --- | --- |
| 61,839 | 3,560 | H W C | W C a |
| 64,413 | 2,372 | W C a | C a b |
| 66,987 | 1,184 | C a b | a b c |
| 69,537 | 4, 6, 7 | | returning station stores ¬a, b, c |

Here a, b, c denote **accepted** bits. For a normal orbit, a is the
program's first function of H W C, b its second function of W C a, and c
its last function of C a b. A diagnostic can replace any subset of these
single cells as they occur. The rest of the flight uses the changed bits.
All eight choices of replacement word use the same western program. The
east of the incoming packet is arbitrary.

## How it fits

The 69,537-tick [Holly return](../../hidden_tile/holly_home/README.md) leaves 792
westbound commands after landing. A [Toggle contact](../../hidden_tile/holly_toggle/README.md)
takes 18 commands and exposes a pin eleven ticks into its eleventh command.
The new routing costs 189 commands before the first contact, 180 between
successive contacts and 189 after the last contact. The total is
189 + 18 + 180 + 18 + 180 + 18 + 189 = 792.

Each pre-contact route has two parts. A Boolean table on H W C splits
into a four-bit setting for W = 0 and one for W = 1. The first part writes
the W = 0 cases, preserving the other four. Its length is 92 commands at
entry or 83 when resuming after a contact. The 97-command second part
writes the W = 1 cases, preserving the first four. Search tracked the
ordered eight labels in the nine-phase Holly transition graph. Two labels
could merge only for the selected W and a common C. Tracking length
modulo nine allowed exact cost padding by full rotations. The files
contain 48 packed witnesses. Lean checks their costs and all phase actions
in the kernel, independently of the search.

## What is proved

All modules below begin with `Rule30.DoubleTapePentRadixThree`. Names are
relative to `Rule30.HiddenTile.Holly.Home.Radix`.

- The base module checks the packed routes for every Boolean function.
  `Turn` proves `Three.Round.pins`, `.second`, `.third`, `.written` and
  `.returns`. The latter identifies the unedited trajectory.
- `Path` proves composition of route segments with their support bounds,
  packet transitions and protected column. `Run` and `Alarm` lift any
  checked 792-command route to an arbitrary infinite stream.
  `Station.Ready.spatial` and `.vertical` give the exact all-tick alarms.
  At tick 69,537 k + 965 the detector recognizes precisely logical 000.
  `.compare` confines state-dependent differences at site −850 to
  tick 69,537 k + 1,291. `.forever` gives the periodic heartbeat on a
  quiet run under repeating controls. `Station.Repeats.exterior` and
  `Station.periodic` give bounded periodic tails for repeating controls.
- `Read` proves `Three.serial`, linking all three pin samples of every
  turn to the next register sites. `Three.reread` proves that a
  recirculating suffix keeps any three edited inputs indefinitely and
  exposes them in the same order on every subsequent flight.
- `Example` uses the same AND of all three bits at each contact.
  `Three.Example.quiet` proves permanent silence from 111.
  `.writes` and `.triple` prove effects on any chosen turn. Clearing
  the first generated high makes both later pins low and the next register
  000. Clearing just the second or just the third first gives 100 or 110,
  then 000 on the following register. `.report` gives all alarm times
  measured from the station just after intervention.

## Replay

```sh
python3 -m unittest discover -s tests -p test_double_tape_pent_radix_three.py
python3 -m research double_tape_pent_radix_three 111 128,128,128 128,128,128 --flip 0 0 --scan
```

The replay constructs the command tape from the masks alone and checks a
single raw Rule 30 cone. It samples each contact and both adjacent packets.
Mask bit j is the function value on the three-bit logical input j, with
the head most significant. Edits use zero-based turn and slot indices.
The example reads 100 on the first flight, returns 000 and detects its
first alarm at tick 70,502. The optional scan checks every complete window
on the finite column prefix. The infinite statement is the Lean proof.

The station holds three bits. This gives repeated serial feedback with a
fixed detector. An unbounded queue still requires a way to retain a growing
number of pending digits and to supply them later without precomputed
commands.
