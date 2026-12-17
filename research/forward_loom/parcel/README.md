# A changed write reaches the next sweep

At tick 76 the last symbol of a stationary packet controls an
alarm arbitrarily far in the future. It can pass any even number
of older vacant groups. The bit goes out to site 4 and comes back
on every visit. **Changing only site 3 at tick 76 reverses the
eventual alarm in both directions** on this family.

## One ordinary trajectory per input

Use the [Harvest](../harvest/README.md) source with word b w.
The cyclic program is `(01, 11, 00, 0001)`. Expand each letter of
`01 b w` to x010 for that letter x. Both values of b have the same
length, eastern word 1130, and the same control strip except for
one prescribed temporal digit at tick 42. The installer knows b,
the remaining raw letters w and their length. It does not run the
tag program or compute its alarm date.

| Tick | Observation |
| ---: | --- |
| 16 | Sites 0 through 3 contain the first ordinary 0001. |
| 42 | Site 0 contains b. Sites 1 and 2 are clear. |
| 43 | Site 1 contains b. Every other site is identical for both b. |
| 76 | Sites 0 through 3 contain 000b. |
| 162 | The register is ready to consume w. |

The optional slot at 76 issues 0001 for b=1 and is vacant for b=0.
The queue at the next source boundary is exactly the older records
for w followed by the packet from 16 and the optional packet from
76. Choosing b also determines whether the tag phase is two or
zero there. The detector is the first consecutive lows at site 0.
For every w it signals exactly when the ordinary program issues
11. Changing site 3 at 76 on a copy gives the opposite b alarm
criterion with the same w. A separate intervention on site 1 at
43 gives the entire opposite execution.

## Waiting behind older records

Take w = (00)^k. The older data are 2k compulsory pairs. Set
T = 162+108k. Each raw vacancy begins at 162+54j for j below 2k.
Site 2 holds !b. Twelve ticks later the three nearest eastern
cells are clear and site 4 holds b. Three ticks after that site 1
holds !b. The same formulas with b reversed hold in the edited
execution.

At T+22 site 4 again holds the bit that was at site 3 at 76.
For b=1 the word 0001 appears on sites 0 through 3 at T+14 and
sites 1 through 4 at T+22. At T+26 the first 01 at sites 0 and
1 coincides with 11 at sites 3 and 4. Site 0 stays low at T+27,
its first missed odd beat. For b=0 the generated 0001 circulates
indefinitely and every odd beat is high.

Changing just one of the following sites on separate copies of
the high run suppresses the alarm forever.

* Site 1 at tick 43
* Site 3 at tick 76
* Site 3 at T+14
* Site 4 at T+22

The low input can be made to signal at T+26 by either early
change. Both ordinary runs have no edits.

## Which packet reaches the front?

Two source statements use the same high physical trajectory.

* **Productive pair.** For the source `01 b (00)^k` just described,
  the older packet from tick 16 reaches the head first. The
  optional write at 76 controls its read phase. With b=1 the
  mark is at tag command 12k+25. With b=0 the single packet keeps
  circulating.
* **Single packet.** For the separate source `01 (00)^k`, take the
  high row as its encoding. Use tick 76 as its first ordinary
  issue. Tick 16 is outside this correspondence. The issue at
  command 8k+11 appends the only 0001. At command 8k+14+2j
  there are exactly 2(2k−j) zeros followed by that packet, for
  every j from zero through 2k. At command 12k+14 the queue is
  exactly the packet from tick 76. Three commands later it issues
  11. The two late appearances and all individual vetoes use the
  same physical times as above.

The one-bit channel suffices for the variable last symbol in this
family. Independent simultaneous writes, arbitrary packet contents
and an unrestricted writable FIFO remain open. The unbounded wait
is filled with older 00 records. No independent new populated
packets are written during that wait.

## Verification

* [Code](../../../Rule30/ForwardLoomParcelCode.lean) proves the periodic
  ends. [Input](../../../Rule30/ForwardLoomParcelInput.lean) shows the
  full-row difference at tick 43 and the local packet at 76.
* [Source](../../../Rule30/ForwardLoomParcelSource.lean) and
  [Signal](../../../Rule30/ForwardLoomParcelSignal.lean) prove the two
  criteria on arbitrary continuations.
* [Wait](../../../Rule30/ForwardLoomParcelWait.lean) and
  [Return](../../../Rule30/ForwardLoomParcelReturn.lean) prove the repeated
  motion and the contact after the blanks.
* [Queue](../../../Rule30/ForwardLoomParcelQueue.lean),
  [Single](../../../Rule30/ForwardLoomParcelSingle.lean) and
  [Chain](../../../Rule30/ForwardLoomParcelChain.lean) prove the command
  indices, queue contents and one-cell diagnostics.

Run `python -m research forward_loom_parcel 2` for an alarm at tick 404.
The productive pair marks at command 49 and the single-packet
source at command 41. Run `python -m unittest discover -s tests -p test_forward_loom_parcel.py`
for the replay suite.
