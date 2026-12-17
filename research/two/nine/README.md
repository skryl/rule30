# Every update of a nine-state Rule 30 packet

One packet supports all **387,420,489** functions from nine states to
nine states. The [compiler](../../../Rule30/TwoNineLibrary.lean) gives each
function exactly 387 turns, or 5,031 ticks. It takes a table of nine
outputs as input. The same compiled tape works for all starting states.

One turn reads a 19-bit command immediately to the west, advances 13
ordinary Rule 30 ticks and moves the packet origin six sites west.
The [physical key proof](../../../Rule30/TwoNine.lean) allows arbitrary material
east of the stated width. The complete unread western tape is restored
at the new origin. Both packet and command integers have the westernmost
site in the least significant bit.

| Label | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Packet | 2254 | 1428 | 8026 | 6584 | 568 | 8552 | 2104 | 1848 | 2024 |
| Width | 12 | 11 | 13 | 13 | 13 | 14 | 12 | 11 | 13 |

Four sites suffice to read a valid packet, at offsets 4, 5, 8 and 9.
The full width in the table is the hypothesis for another update.
The Python reader also checks all those cells.

## The four keys

With Q = 288470 the output strings below list the new labels in
input order 0 through 8.

| Key | Commands | Output |
| ---: | --- | --- |
| 0 | Q | 120456783 |
| 1 | 332238, Q, Q | 362450781 |
| 2 | 240558, Q, Q, Q | 015638748 |
| 3 | 280053, Q, Q, Q | 201668735 |

Most returns follow by certified one- and three-tick prefix steps.
For a few steps this bound discards a necessary cell. Given n known
bits, m requested output bits and 13 ticks, exactly
max(0, m + 26 − n) additional input bits suffice by the light cone.
Lean checks all assignments to those bits, at most 128 per exceptional
step. The resulting guarantees hold for every continuation.

## A constructive compiler

[Switch.checked](../../../Rule30/TwoNineSwitch.lean) verifies a script for
each ordered pair a,b and each of two operations. An exchange swaps
a and b. A merge sends a to b and leaves every other label fixed.
Every script costs 43 turns, including the cases a = b. For exchanges
only the two permutation keys are needed. For a merge of distinct
labels the script uses one of the last two keys between permutations.
The witnesses can be found by grouping permutation words by total
turn cost and testing both sides of a possible merge.

For a target f, process source labels i from 0 through 8. At a stage
let a be the current image of i and b = f(i). If some earlier source
already has image b, merge a into b. Otherwise exchange a and b.
The invariant is that processed sources have their desired images and
every unprocessed source has an image unique among all nine sources.
Consequently the next stage leaves every earlier answer in place.
Every output function uses nine switches, and every switch works
for every starting label.

[Device.transfer](../../../Rule30/TwoNineLibrary.lean) proves the final packet
and unused tape. [Streams](../../../Rule30/TwoNineStream.lean) compose positive
length devices with no bound on the number of returns. For ultimately
periodic commands the [periodic compiler](../../../Rule30/TwoNineStreamPeriod.lean)
supplies a single finite encoding. The packet itself stores only nine
states. [Two-trit arithmetic](../nine_pair/README.md) uses those states as
two small independent registers.

## Replay

```sh
lake build Rule30.TwoNineLibrary
python3 -m research two_nine
python3 -m unittest discover -s tests -p 'test_two_nine.py'
```

The example replays four applications on one uninterrupted light cone
and reads 0, 1, 2, 8, 0. The tests compare the Python and Lean switch
certificates, exercise every switch at every label, cover every output
rank, and vary both exteriors. The larger continuous-cone tests use
the repository's `orbit_fast` and `preload_fast` helpers.
